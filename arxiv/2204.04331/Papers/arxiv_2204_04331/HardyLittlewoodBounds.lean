module

public import Papers.arxiv_2204_04331.FractionalBounds

import Mathlib.Analysis.PSeries

/-!
# Strong and Weak Variable-Exponent Bounds for the Hardy–Littlewood Maximal Operator

Formalization of the strong `(p(·), p(·))` and weak `(p(·), p(·))` inequalities for the
uncentered discrete Hardy–Littlewood maximal operator `M = M_0` on `ℓ^{p(·)}(ℤ)` from Section 6
of `arXiv:2204.04331` (`main.tex`, lines 917–1038), together with
`α = 0` specialization lemmas, sharpness and proof-step counterexamples, and intended-domain
non-vacuity witnesses.

## Main declarations

* `α = 0` specialization and superlevel helpers (`main.tex` lines 919–924):
  `Papers.arxiv_2204_04331.varExpFracConj_zero_apply`,
  `Papers.arxiv_2204_04331.varExpFracConj_zero`,
  `Papers.arxiv_2204_04331.discreteHLMaximalENorm_lt_top_of_memVarSeqSpace`,
  `Papers.arxiv_2204_04331.setOf_ofReal_lt_discreteHLMaximalENorm_eq`.
* Strong `(p(·), p(·))` inequality for `M` (`main.tex` lines 941–971):
  `Papers.arxiv_2204_04331.hlMaximal_strong_varExp`, proved directly via the Section 6
  asymptotic `ℓ^{p_∞}(ℤ)` comparison argument (`discreteHLMaximal_summable_rpow`, `sak_lem1_cd5`,
  `sak_lem1_cd6`, and `discreteHLMaximal_le_of_bdd`).
* Counterexample without `LH_∞(ℤ)` (`main.tex` lines 941–945):
  `Papers.arxiv_2204_04331.isBoundedExponent_ite_dyadicBlock`,
  `Papers.arxiv_2204_04331.hlMaximal_strong_counterexample_no_logHolder`.
* Weak `(p(·), p(·))` inequality for `M` (`main.tex` lines 975–1037):
  `Papers.arxiv_2204_04331.hlMaximal_weak_varExp`,
  `Papers.arxiv_2204_04331.hlMaximal_weak_varExp_iSup`, and
  `Papers.arxiv_2204_04331.hlMaximal_weak_varExp_ennreal`.
* Counterexample to the `p_- = 1` inclusion `ℓ^{p(·)}(ℤ) ⊂ ℓ^1(ℤ)` (`main.tex` line 1019):
  `Papers.arxiv_2204_04331.isBoundedExponent_ite_zero_one_two`,
  `Papers.arxiv_2204_04331.varSeqSpace_not_subset_ell1`.
* Intended-domain non-vacuity witnesses:
  `Papers.arxiv_2204_04331.hlMaximal_strong_varExp_nonvacuity`,
  `Papers.arxiv_2204_04331.hlMaximal_weak_varExp_nonvacuity_inf_one`.

## Source correspondence

* S. S. S. Anupindi and A. M. Alphonse, *The boundedness of Fractional Hardy-Littlewood maximal
  operator on variable `lp(Z)` spaces using Calderon-Zygmund decomposition*, `arXiv:2204.04331`
  (`CC0 1.0`, `main.tex`, Section 6, lines 917–1038):
  - Remark 6.1 (lines 919–924): `varExpFracConj_zero_apply`, `varExpFracConj_zero`,
    `discreteHLMaximalENorm_lt_top_of_memVarSeqSpace`,
    `setOf_ofReal_lt_discreteHLMaximalENorm_eq`.
  - Lemma 6.2 (, lines 927–936): formalized in
    `Papers.arxiv_2204_04331.Exponent` (`sak_lem1_cd5`, `sak_lem1_cd6`) and consumed here in
    `hlMaximal_strong_varExp`.
  - Theorem 6.3 (lines 941–971): `hlMaximal_strong_varExp`,
    `isBoundedExponent_ite_dyadicBlock`, `hlMaximal_strong_counterexample_no_logHolder`.
  - Theorem 6.4 (lines 975–1037): `hlMaximal_weak_varExp`, `hlMaximal_weak_varExp_iSup`,
    `hlMaximal_weak_varExp_ennreal`, `isBoundedExponent_ite_zero_one_two`,
    `varSeqSpace_not_subset_ell1`.

## Formalization Notes

* Section 6 of `main.tex` states Theorem 6.3 in prose for nonnegative sequences `{a(i)}` while
  defining `M` and `‖·‖_{ℓ^{p(·)}(ℤ)}` via `|a|`; our statements apply to all `a : ℤ → ℝ`.
* Theorem 6.3 (`main.tex` lines 941–945) omits the hypothesis `p(·) ∈ LH_∞(ℤ)` from its
  statement even though its proof (lines 959–965) invokes `p_∞` and Lemma 6.2.
  `hlMaximal_strong_counterexample_no_logHolder` constructs `p ∈ 𝒮` with `p_- = 2 > 1` for which
  no finite strong-type constant `C` exists, and `hlMaximal_strong_varExp` proves the boundedness
  with `IsLogHolderInfty p` included (and using the scaled `(CD5)` bound `sak_lem1_cd5` in place
  of the unscaled display on line 965).
* In the proof of Theorem 6.4 (`main.tex` lines 1000–1036), Case 3 misprints `{Ma(n) < t}` on
  line 1003, omits the exponents on `‖a‖_{ℓ^{p_+}}` and `‖a‖_{ℓ^{p_-}}` on lines 1013–1014, and
  claims on line 1019 that `ℓ^{p(·)}(ℤ) ⊂ ℓ^1(ℤ)` when `p_- = 1`.
  `varSeqSpace_not_subset_ell1` exhibits `p ∈ 𝒮 ∩ LH_∞(ℤ)` with `p_- = 1` and
  `a ∈ ℓ^{p(·)}(ℤ) \ ℓ^1(ℤ)`, while Theorem 6.4 itself holds unconditionally via the `α = 0`
  specialization of `fractionalMaximal_weak_varExp` (`hlMaximal_weak_varExp`).
-/

public section

namespace Papers.arxiv_2204_04331

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators ENNReal

/-! ### 1. `α = 0` Specialization and Superlevel Helpers -/

/-- Pointwise evaluation of `varExpFracConj` at `α = 0`: `varExpFracConj 0 p n = p n`. -/
theorem varExpFracConj_zero_apply (p : ℤ → ℝ) (n : ℤ) :
    varExpFracConj 0 p n = p n := by
  rw [varExpFracConj_def, zero_mul, sub_zero, div_one]

/-- At `α = 0`, the fractional Sobolev conjugate exponent `varExpFracConj 0 p` equals `p`. -/
@[simp, grind =] theorem varExpFracConj_zero (p : ℤ → ℝ) :
    varExpFracConj 0 p = p :=
  funext (varExpFracConj_zero_apply p)

/-- Pointwise finiteness of `discreteHLMaximalENorm a n` for every `a ∈ ℓ^{p(·)}(ℤ)` when
`p ∈ 𝒮`. -/
theorem discreteHLMaximalENorm_lt_top_of_memVarSeqSpace {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (ha : MemVarSeqSpace p hp a) (n : ℤ) :
    discreteHLMaximalENorm a n < ⊤ := by
  rw [discreteHLMaximalENorm_def]
  exact discreteFracMaximalENorm_lt_top_of_memVarSeqSpace hp_bdd
    (by simp only [zero_mul, zero_le_one]) ha n

/-- Equivalence of the `ℝ≥0∞`-valued and real-valued superlevel sets `{M a > t}` for
`a ∈ ℓ^{p(·)}(ℤ)` when `p ∈ 𝒮` and `0 ≤ t`. -/
theorem setOf_ofReal_lt_discreteHLMaximalENorm_eq {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (ha : MemVarSeqSpace p hp a)
    {t : ℝ} (ht : 0 ≤ t) :
    {n : ℤ | ENNReal.ofReal t < discreteHLMaximalENorm a n} =
      {n : ℤ | t < discreteHLMaximal a n} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  have hfin := discreteHLMaximalENorm_lt_top_of_memVarSeqSpace hp_bdd ha n
  rw [← ENNReal.ofReal_toReal hfin.ne, discreteHLMaximal_def, discreteFracMaximal_def,
    ← discreteHLMaximalENorm_def]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht

/-! ### 2. Strong `(p(·), p(·))` Inequality for `M` -/

private lemma pos_of_one_lt_nat_mul_hl {N : ℕ} {r : ℝ} (hr : 0 < r) (hNr : 1 < (N : ℝ) * r) :
    0 < (N : ℝ) := by
  by_contra h
  rw [not_lt] at h
  have : (N : ℝ) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hr.le
  linarith

private lemma hlMaximal_strong_varExp_unit {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    (hp_inf : 1 < varExpInf p) {C_p pInf : ℝ} (hlh_p : IsLogHolderInftyWith p C_p pInf) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ b : ℤ → ℝ, MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) b →
        varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) b ≤ 1 →
        MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) (discreteHLMaximal b) ∧
        varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) (discreteHLMaximal b) ≤ ε⁻¹ := by
  have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
  have hp0 : ∀ n : ℤ, 0 ≤ p n := fun n ↦ zero_le_one.trans (hp n)
  have hp_inf_pos : 0 < varExpInf p := zero_lt_one.trans hp_inf
  have hpInf_pos : 0 < pInf := hlh_p.pos_limit
  have hpInf_gt_one : 1 < pInf :=
    hp_inf.trans_le (varExpInf_le_limit_of_isLogHolderInftyWith hlh_p)
  obtain ⟨N, hN_mul, hN_sum⟩ := exists_nat_tsum_logHolderDecay_rpow_le_one hpInf_pos
  have hN_pos : 0 < (N : ℝ) := pos_of_one_lt_nat_mul_hl hpInf_pos hN_mul
  obtain ⟨C_M, hCM_pos, hCM_bound⟩ := discreteHLMaximal_summable_rpow hpInf_gt_one
  set E_p : ℝ := Real.exp ((N : ℝ) * C_p)
  have hEp_ge1 : 1 ≤ E_p := Real.one_le_exp (mul_nonneg hN_pos.le hlh_p.pos_const.le)
  set K_tot : ℝ := E_p * (C_M * (2 * E_p) + 1)
  have hKtot_ge1 : 1 ≤ K_tot := by
    have hinner : 1 ≤ C_M * (2 * E_p) + 1 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le hEp_ge1 hinner
  have hKtot_pos : 0 < K_tot := zero_lt_one.trans_le hKtot_ge1
  set ε : ℝ := K_tot ^ (-(varExpInf p)⁻¹)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hKtot_pos _
  have hε_le1 : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hKtot_ge1 (neg_nonpos.mpr (inv_nonneg.mpr hp_inf_pos.le))
  refine ⟨ε, hε_pos, hε_le1, fun b hb_mem hb_norm ↦ ?_⟩
  have hb_abs : ∀ k : ℤ, |b k| ≤ 1 := abs_le_one_of_varSeqNorm_le_one hb_mem hb_norm
  have hb_mod : varSeqModular p hp b ≤ 1 :=
    (varSeqModular_le_varSeqNorm_of_le_one hb_mem hb_norm).trans
      (ENNReal.ofReal_le_one.mpr hb_norm)
  obtain ⟨hb_sum_p, hb_tsum_p⟩ := (varSeqModular_le_one_iff p hp b).1 hb_mod
  have hb_sum_pInf : Summable (fun k : ℤ ↦ |b k| ^ pInf) := by
    have h_univ := summable_rpow_limit_of_summable_varExp hlh_p hN_mul Set.univ
      (fun y _ ↦ abs_nonneg (b y)) (fun y _ ↦ hb_abs y)
      (hb_sum_p.comp_injective Subtype.coe_injective)
    exact (Equiv.Set.univ ℤ).summable_iff.mp h_univ
  have hb_tsum_pInf : ∑' k : ℤ, |b k| ^ pInf ≤ 2 * E_p := by
    have hcd6 := sak_lem1_cd6 hlh_p hN_mul Set.univ
      (fun y _ ↦ abs_nonneg (b y)) (fun y _ ↦ hb_abs y)
      (hb_sum_p.comp_injective Subtype.coe_injective)
    rw [tsum_univ (fun k : ℤ ↦ |b k| ^ pInf), tsum_univ (fun k : ℤ ↦ |b k| ^ p k),
      tsum_univ (fun k : ℤ ↦ logHolderDecay (N : ℝ) k ^ pInf)] at hcd6
    calc
      ∑' k : ℤ, |b k| ^ pInf ≤ E_p * ∑' k : ℤ, |b k| ^ p k +
          E_p * ∑' k : ℤ, logHolderDecay (N : ℝ) k ^ pInf := hcd6
      _ ≤ E_p * 1 + E_p * 1 := by gcongr
      _ = 2 * E_p := by ring
  obtain ⟨hM_sum_pInf, hM_tsum_pInf⟩ := hCM_bound b hb_sum_pInf
  have hM_le1 : ∀ n : ℤ, discreteHLMaximal b n ≤ 1 := discreteHLMaximal_le_of_bdd hb_abs
  have hM_sum_p : Summable (fun n : ℤ ↦ |discreteHLMaximal b n| ^ p n) := by
    have h_univ := summable_rpow_varExp_of_summable_limit hlh_p hp0 hN_mul Set.univ
      (fun y _ ↦ discreteHLMaximal_nonneg b y) (fun y _ ↦ hM_le1 y)
      (hM_sum_pInf.comp_injective Subtype.coe_injective)
    have h_real : Summable (fun n : ℤ ↦ discreteHLMaximal b n ^ p n) :=
      (Equiv.Set.univ ℤ).summable_iff.mp h_univ
    exact h_real.congr fun n ↦ by rw [abs_of_nonneg (discreteHLMaximal_nonneg b n)]
  have hM_tsum_p : ∑' n : ℤ, |discreteHLMaximal b n| ^ p n ≤ K_tot := by
    have hcd5 := sak_lem1_cd5 hlh_p hp0 hN_mul Set.univ
      (fun y _ ↦ discreteHLMaximal_nonneg b y) (fun y _ ↦ hM_le1 y)
      (hM_sum_pInf.comp_injective Subtype.coe_injective)
    rw [tsum_univ (fun n : ℤ ↦ discreteHLMaximal b n ^ p n),
      tsum_univ (fun n : ℤ ↦ discreteHLMaximal b n ^ pInf),
      tsum_univ (fun n : ℤ ↦ logHolderDecay (N : ℝ) n ^ pInf)] at hcd5
    have habs_eq : (∑' n : ℤ, |discreteHLMaximal b n| ^ p n) =
        ∑' n : ℤ, discreteHLMaximal b n ^ p n :=
      tsum_congr fun n ↦ by rw [abs_of_nonneg (discreteHLMaximal_nonneg b n)]
    rw [habs_eq]
    have hM_bound_Ep : ∑' n : ℤ, discreteHLMaximal b n ^ pInf ≤ C_M * (2 * E_p) :=
      hM_tsum_pInf.trans (mul_le_mul_of_nonneg_left hb_tsum_pInf hCM_pos.le)
    calc
      ∑' n : ℤ, discreteHLMaximal b n ^ p n
        ≤ E_p * ∑' n : ℤ, discreteHLMaximal b n ^ pInf +
            E_p * ∑' n : ℤ, logHolderDecay (N : ℝ) n ^ pInf := hcd5
      _ ≤ E_p * (C_M * (2 * E_p)) + E_p * 1 := by gcongr
      _ = K_tot := by dsimp only [K_tot]; ring
  have hmod_unscaled : varSeqModular p hp (discreteHLMaximal b) ≤ ENNReal.ofReal K_tot := by
    rw [varSeqModular_eq_ofReal_tsum hM_sum_p]
    exact ENNReal.ofReal_le_ofReal hM_tsum_p
  have hmod_scaled : varSeqModular p hp (fun n ↦ discreteHLMaximal b n / ε⁻¹) ≤ 1 := by
    have hdiv_eq : (fun n ↦ discreteHLMaximal b n / ε⁻¹) = ε • discreteHLMaximal b := by
      ext n
      rw [Pi.smul_apply, smul_eq_mul, div_inv_eq_mul, mul_comm]
    have hε_pow : ε ^ varExpInf p = K_tot⁻¹ := by
      dsimp only [ε]
      rw [← Real.rpow_mul hKtot_pos.le, neg_mul, inv_mul_cancel₀ hp_inf_pos.ne', Real.rpow_neg_one]
    rw [hdiv_eq]
    calc
      varSeqModular p hp (ε • discreteHLMaximal b)
        ≤ ENNReal.ofReal (ε ^ varExpInf p) * varSeqModular p hp (discreteHLMaximal b) :=
          (varSeqModular_smul_of_le_one hp_bdd hε_pos hε_le1 (discreteHLMaximal b)).2
      _ ≤ ENNReal.ofReal K_tot⁻¹ * ENNReal.ofReal K_tot := by
          rw [hε_pow]
          exact mul_le_mul_right hmod_unscaled _
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hKtot_pos.le),
            inv_mul_cancel₀ hKtot_pos.ne', ENNReal.ofReal_one]
  exact ⟨(memVarSeqSpace_iff_exists_le_one p hp _).2 ⟨ε⁻¹, inv_pos.mpr hε_pos, hmod_scaled⟩,
    varSeqNorm_le_of_varSeqModular_le_one (inv_pos.mpr hε_pos) hmod_scaled⟩

/-- Strong `(p(·), p(·))` inequality for the uncentered discrete Hardy–Littlewood maximal operator
`M` on `ℓ^{p(·)}(ℤ)`: for `p ∈ 𝒮` with `1 < p_-` and `p ∈ LH_∞(ℤ)`, there exists `C > 0` such that
every `a ∈ ℓ^{p(·)}(ℤ)` satisfies `M a(n) < ∞` everywhere, `M a ∈ ℓ^{p(·)}(ℤ)`, and
`‖M a‖_{ℓ^{p(·)}(ℤ)} ≤ C ‖a‖_{ℓ^{p(·)}(ℤ)}`. -/
theorem hlMaximal_strong_varExp {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    (hp_inf : 1 < varExpInf p) (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      (∀ n : ℤ, discreteHLMaximalENorm a n < ⊤) ∧
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) (discreteHLMaximal a) ∧
      varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) (discreteHLMaximal a) ≤
        C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  rw [isLogHolderInfty_iff] at hp_lh
  rcases hp_lh with ⟨C_p, pInf, hlh_p⟩
  obtain ⟨ε, hε_pos, -, hunit⟩ := hlMaximal_strong_varExp_unit hp_bdd hp_inf hlh_p
  have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
  refine ⟨ε⁻¹, inv_pos.mpr hε_pos, fun a ha ↦ ?_⟩
  refine ⟨discreteHLMaximalENorm_lt_top_of_memVarSeqSpace hp_bdd ha, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hzero : discreteHLMaximal 0 = 0 := funext fun n ↦ discreteHLMaximal_zero n
    rw [hzero, varSeqNorm_zero, mul_zero]
    exact ⟨memVarSeqSpace_zero p hp, le_rfl⟩
  · have hN_pos : 0 < varSeqNorm p hp a := (varSeqNorm_pos_iff ha).2 ha0
    set N : ℝ := varSeqNorm p hp a
    set b : ℤ → ℝ := N⁻¹ • a
    have hb_mem : MemVarSeqSpace p hp b := ha.smul N⁻¹
    have hb_norm : varSeqNorm p hp b ≤ 1 := by
      dsimp only [b]
      rw [varSeqNorm_smul, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_cancel₀ hN_pos.ne']
    obtain ⟨hb_pmem, hb_pnorm⟩ := hunit b hb_mem hb_norm
    have ha_eq : a = N • b := by
      ext k
      simp only [b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    have hmax_eq : discreteHLMaximal a = N • discreteHLMaximal b := by
      ext n
      nth_rw 1 [ha_eq]
      rw [discreteHLMaximal_const_smul, abs_of_pos hN_pos, Pi.smul_apply, smul_eq_mul]
    rw [hmax_eq]
    refine ⟨hb_pmem.smul N, ?_⟩
    rw [varSeqNorm_smul, abs_of_pos hN_pos, mul_comm N _]
    exact mul_le_mul_of_nonneg_right hb_pnorm hN_pos.le

/-! ### 3. Counterexample to Strong `(p(·), p(·))` Boundedness Without `LH_∞(ℤ)` -/

/-- The dyadic-block exponent `p k = 3` on `⋃_{m ≥ 1} [2 * 4^m, 3 * 4^m - 1]` and `2` otherwise
belongs to `𝒮`. -/
theorem isBoundedExponent_ite_dyadicBlock :
    IsBoundedExponent (fun k : ℤ ↦
      @ite _ (∃ m : ℕ, 1 ≤ m ∧ k ∈ Finset.Icc ((2 : ℤ) * 4 ^ m) (3 * 4 ^ m - 1))
        (Classical.propDecidable _) (3 : ℝ) 2) := by
  rw [isBoundedExponent_iff]
  refine ⟨fun k ↦ ?_, ⟨3, fun _ ⟨k, hk⟩ ↦ ?_⟩⟩
  · split_ifs <;> norm_num
  · rw [← hk]
    dsimp only
    split_ifs <;> norm_num

private lemma dyadicBlock_not_mem_right_half {m : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc ((3 : ℤ) * 4 ^ m) (4 * 4 ^ m - 1)) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ k ∈ Finset.Icc ((2 : ℤ) * 4 ^ n) (3 * 4 ^ n - 1) := by
  rw [Finset.mem_Icc] at hk
  rintro ⟨n, _, hkn⟩
  rw [Finset.mem_Icc] at hkn
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have hpow : (4 : ℤ) ^ (n + 1) ≤ (4 : ℤ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    have hpow' : (4 : ℤ) * 4 ^ n ≤ 4 ^ m := by simpa only [pow_succ'] using hpow
    have h4pos : (0 : ℤ) < 4 ^ n := pow_pos (by norm_num) n
    omega
  · omega
  · have hpow : (4 : ℤ) ^ (m + 1) ≤ (4 : ℤ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
    have hpow' : (4 : ℤ) * 4 ^ m ≤ 4 ^ n := by simpa only [pow_succ'] using hpow
    have h4pos : (0 : ℤ) < 4 ^ n := pow_pos (by norm_num) n
    omega

private lemma card_dyadicBlock_left (m : ℕ) :
    ((Finset.Icc ((2 : ℤ) * 4 ^ m) (3 * 4 ^ m - 1)).card : ℝ) = (4 : ℝ) ^ m := by
  rw [Int.card_Icc]
  have heq : 3 * (4 : ℤ) ^ m - 1 + 1 - 2 * 4 ^ m = (4 : ℤ) ^ m := by ring
  rw [heq]
  have hnat : ((4 : ℤ) ^ m).toNat = 4 ^ m := by
    have hcast : (((4 ^ m : ℕ) : ℤ)).toNat = 4 ^ m := Int.toNat_natCast (4 ^ m)
    simpa only [Int.natCast_pow, Nat.cast_ofNat] using hcast
  rw [hnat]
  push_cast
  rfl

private lemma card_dyadicBlock_right (m : ℕ) :
    ((Finset.Icc ((3 : ℤ) * 4 ^ m) (4 * 4 ^ m - 1)).card : ℝ) = (4 : ℝ) ^ m := by
  rw [Int.card_Icc]
  have heq : 4 * (4 : ℤ) ^ m - 1 + 1 - 3 * 4 ^ m = (4 : ℤ) ^ m := by ring
  rw [heq]
  have hnat : ((4 : ℤ) ^ m).toNat = 4 ^ m := by
    have hcast : (((4 ^ m : ℕ) : ℤ)).toNat = 4 ^ m := Int.toNat_natCast (4 ^ m)
    simpa only [Int.natCast_pow, Nat.cast_ofNat] using hcast
  rw [hnat]
  push_cast
  rfl

private lemma card_dyadicBlock_full (m : ℕ) :
    ((Finset.Icc ((2 : ℤ) * 4 ^ m) (4 * 4 ^ m - 1)).card : ℝ) = 2 * (4 : ℝ) ^ m := by
  rw [Int.card_Icc]
  have heq : 4 * (4 : ℤ) ^ m - 1 + 1 - 2 * 4 ^ m = 2 * (4 : ℤ) ^ m := by ring
  rw [heq]
  have hnat : (2 * (4 : ℤ) ^ m).toNat = 2 * 4 ^ m := by
    have hcast : (((2 * 4 ^ m : ℕ) : ℤ)).toNat = 2 * 4 ^ m := Int.toNat_natCast (2 * 4 ^ m)
    simpa only [Nat.cast_mul, Int.natCast_pow, Nat.cast_ofNat] using hcast
  rw [hnat]
  push_cast
  rfl

private lemma dyadicBlock_varSeqNorm_input_le {p : ℤ → ℝ} {hp : ∀ k : ℤ, 1 ≤ p k} (r : ℕ)
    (hp_on_K : ∀ k ∈ Finset.Icc ((2 : ℤ) * 4 ^ (3 * r)) (3 * 4 ^ (3 * r) - 1), p k = 3) :
    let K : Finset ℤ := Finset.Icc ((2 : ℤ) * 4 ^ (3 * r)) (3 * 4 ^ (3 * r) - 1)
    let R : ℝ := (2 : ℝ) ^ r
    let a : ℤ → ℝ := (K : Set ℤ).indicator (fun _ ↦ (R ^ 3)⁻¹)
    varSeqNorm p hp a ≤ R⁻¹ := by
  intro K R a
  have hR_pos : 0 < R := pow_pos zero_lt_two r
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have h4pow : (4 : ℝ) ^ (3 * r) = R ^ 6 := by
    dsimp only [R]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    omega
  refine varSeqNorm_le_of_varSeqModular_le_one hRinv_pos ?_
  rw [varSeqModular_eq_tsum]
  have hsupp : ∀ k ∉ K, ENNReal.ofReal (|a k / R⁻¹| ^ p k) = 0 := by
    intro k hk
    have hk_not : k ∉ (K : Set ℤ) := by simpa only [Finset.mem_coe] using hk
    simp only [a, Set.indicator_of_notMem hk_not, zero_div, abs_zero,
      Real.zero_rpow (zero_lt_one.trans_le (hp k)).ne', ENNReal.ofReal_zero]
  rw [tsum_eq_sum hsupp, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  refine ENNReal.ofReal_le_one.mpr (le_of_eq ?_)
  have hterm : ∀ k ∈ K, |a k / R⁻¹| ^ p k = (R ^ 6)⁻¹ := by
    intro k hk
    have hk_mem : k ∈ (K : Set ℤ) := Finset.mem_coe.mpr hk
    have hdiv : a k / R⁻¹ = (R ^ 2)⁻¹ := by
      simp only [a, Set.indicator_of_mem hk_mem]
      field_simp
    rw [hdiv, hp_on_K k hk, abs_of_pos (inv_pos.mpr (pow_pos hR_pos 2)),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow, ← pow_mul]
  calc
    ∑ k ∈ K, |a k / R⁻¹| ^ p k = ∑ _k ∈ K, (R ^ 6)⁻¹ := Finset.sum_congr rfl hterm
    _ = (K.card : ℝ) * (R ^ 6)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = R ^ 6 * (R ^ 6)⁻¹ := by rw [card_dyadicBlock_left (3 * r), h4pow]
    _ = 1 := mul_inv_cancel₀ (pow_pos hR_pos 6).ne'

private lemma dyadicBlock_memVarSeqSpace_hlMaximal {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    (hp_ge2 : ∀ k : ℤ, 2 ≤ p k) {s : Finset ℤ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let a : ℤ → ℝ := (s : Set ℤ).indicator (fun _ ↦ c)
    MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) (discreteHLMaximal a) := by
  intro a
  have ha_abs1 : ∀ k : ℤ, |a k| ≤ 1 := fun k ↦ by
    by_cases hk : k ∈ (s : Set ℤ)
    · simp only [a, Set.indicator_of_mem hk, abs_of_nonneg hc0]
      exact hc1
    · simp only [a, Set.indicator_of_notMem hk, abs_zero, zero_le_one]
  have ha_sum2 : Summable (fun k : ℤ ↦ |a k| ^ (2 : ℝ)) := by
    refine summable_of_ne_finset_zero (s := s) fun k hk ↦ ?_
    have hk_not : k ∉ (s : Set ℤ) := by simpa only [Finset.mem_coe] using hk
    simp only [a, Set.indicator_of_notMem hk_not, abs_zero]
    norm_num
  obtain ⟨_, _, hbound2⟩ := discreteHLMaximal_summable_rpow one_lt_two
  obtain ⟨hM_sum2, -⟩ := hbound2 a ha_sum2
  have hM_le1 : ∀ k : ℤ, discreteHLMaximal a k ≤ 1 := discreteHLMaximal_le_of_bdd ha_abs1
  rw [memVarSeqSpace_iff_summable_rpow hp_bdd]
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun k ↦ ?_) hM_sum2
  rw [abs_of_nonneg (discreteHLMaximal_nonneg a k)]
  rcases eq_or_lt_of_le (discreteHLMaximal_nonneg a k) with hk0 | hkpos
  · rw [← hk0, Real.zero_rpow (by linarith [hp_ge2 k] : p k ≠ 0),
      Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  · exact Real.rpow_le_rpow_of_exponent_ge hkpos (hM_le1 k) (hp_ge2 k)

private lemma dyadicBlock_hlMaximal_ge_on_right {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    {r : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc ((3 : ℤ) * 4 ^ (3 * r)) (4 * 4 ^ (3 * r) - 1)) :
    let K : Finset ℤ := Finset.Icc ((2 : ℤ) * 4 ^ (3 * r)) (3 * 4 ^ (3 * r) - 1)
    let R : ℝ := (2 : ℝ) ^ r
    let a : ℤ → ℝ := (K : Set ℤ).indicator (fun _ ↦ (R ^ 3)⁻¹)
    (1 / 2 : ℝ) * (R ^ 3)⁻¹ ≤ discreteHLMaximal a k := by
  intro K R a
  set m : ℕ := 3 * r
  set I : Finset ℤ := Finset.Icc ((2 : ℤ) * 4 ^ m) (4 * 4 ^ m - 1)
  have h4pos : (0 : ℤ) < 4 ^ m := pow_pos (by norm_num) m
  have hI : IsDiscreteInterval I := isDiscreteInterval_Icc (by omega)
  have hkI : k ∈ I := by
    dsimp only [I, m] at hk ⊢
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hKI : K ⊆ I := by
    intro j hj
    dsimp only [K, I, m] at hj ⊢
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hR_pos : 0 < R := pow_pos zero_lt_two r
  have h4pow : (4 : ℝ) ^ m = R ^ 6 := by
    dsimp only [R, m]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    omega
  have ha_mem : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a :=
    memVarSeqSpace_indicator_finset p (one_le_p_of_isBoundedExponent hp_bdd) K _
  have hfin : discreteFracMaximalENorm 0 a k < ⊤ := by
    rw [← discreteHLMaximalENorm_def]
    exact discreteHLMaximalENorm_lt_top_of_memVarSeqSpace hp_bdd ha_mem k
  have hm := mul_sum_abs_le_discreteFracMaximal hfin hI hkI
  rw [← discreteHLMaximal_def, zero_sub, Real.rpow_neg_one, card_dyadicBlock_full m, h4pow] at hm
  have hsum_ge : R ^ 6 * (R ^ 3)⁻¹ ≤ ∑ j ∈ I, |a j| := by
    have hsumK : ∑ j ∈ K, |a j| = R ^ 6 * (R ^ 3)⁻¹ := by
      have hterm : ∀ j ∈ K, |a j| = (R ^ 3)⁻¹ := fun j hj ↦ by
        simp only [a, Set.indicator_of_mem (Finset.mem_coe.mpr hj),
          abs_of_pos (inv_pos.mpr (pow_pos hR_pos 3))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        card_dyadicBlock_left m, h4pow]
    exact hsumK.symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hKI fun _ _ _ ↦ abs_nonneg _)
  have hlhs_eq : (2 * R ^ 6)⁻¹ * (R ^ 6 * (R ^ 3)⁻¹) = (1 / 2 : ℝ) * (R ^ 3)⁻¹ := by
    field_simp
  exact (hlhs_eq ▸ mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (by positivity))).trans hm

/-- Counterexample showing that strong `(p(·), p(·))` boundedness of `M` fails when
`IsLogHolderInfty p` is omitted: the dyadic-block exponent `p` satisfies `p ∈ 𝒮` and
`1 < varExpInf p`, yet for every `C : ℝ` there exists a nonnegative sequence `a ∈ ℓ^{p(·)}(ℤ)`
with `‖M a‖_{ℓ^{p(·)}(ℤ)} > C ‖a‖_{ℓ^{p(·)}(ℤ)}`. -/
theorem hlMaximal_strong_counterexample_no_logHolder :
    let p : ℤ → ℝ := fun k ↦
      @ite _ (∃ m : ℕ, 1 ≤ m ∧ k ∈ Finset.Icc ((2 : ℤ) * 4 ^ m) (3 * 4 ^ m - 1))
        (Classical.propDecidable _) (3 : ℝ) 2
    IsBoundedExponent p ∧ 1 < varExpInf p ∧
      ∀ C : ℝ, ∃ a : ℤ → ℝ,
        (∀ k : ℤ, 0 ≤ a k) ∧
        MemVarSeqSpace p (one_le_p_of_isBoundedExponent isBoundedExponent_ite_dyadicBlock) a ∧
        varSeqNorm p (one_le_p_of_isBoundedExponent isBoundedExponent_ite_dyadicBlock)
          (discreteHLMaximal a) >
          C * varSeqNorm p
            (one_le_p_of_isBoundedExponent isBoundedExponent_ite_dyadicBlock) a := by
  intro p
  have hp_bdd : IsBoundedExponent p := isBoundedExponent_ite_dyadicBlock
  have hp : ∀ k : ℤ, 1 ≤ p k := one_le_p_of_isBoundedExponent hp_bdd
  have hp_ge2 : ∀ k : ℤ, 2 ≤ p k := fun k ↦ by
    dsimp only [p]
    split_ifs <;> norm_num
  have hp_inf : 1 < varExpInf p := by
    rw [varExpInf_def]
    refine lt_of_lt_of_le one_lt_two (le_csInf (Set.range_nonempty p) fun _ ⟨k, hk⟩ ↦ ?_)
    exact hk ▸ hp_ge2 k
  refine ⟨hp_bdd, hp_inf, fun C ↦ ?_⟩
  set r : ℕ := Nat.ceil (2 * max C 0) + 1
  set m : ℕ := 3 * r
  have hm1 : 1 ≤ m := by omega
  set K : Finset ℤ := Finset.Icc ((2 : ℤ) * 4 ^ m) (3 * 4 ^ m - 1)
  set J : Finset ℤ := Finset.Icc ((3 : ℤ) * 4 ^ m) (4 * 4 ^ m - 1)
  set R : ℝ := (2 : ℝ) ^ r
  have hR_pos : 0 < R := pow_pos zero_lt_two r
  have hR_ge1 : 1 ≤ R := one_le_pow₀ one_le_two
  have h2C_lt_R : 2 * max C 0 < R := by
    have hceil : 2 * max C 0 ≤ (Nat.ceil (2 * max C 0) : ℝ) := Nat.le_ceil _
    have hsucc : (Nat.ceil (2 * max C 0) : ℝ) < (r : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (2 * max C 0))
    have hr_lt_2r : (r : ℝ) < R := by
      dsimp only [R]
      exact_mod_cast Nat.lt_two_pow_self
    exact (hceil.trans_lt hsucc).trans hr_lt_2r
  set a : ℤ → ℝ := (K : Set ℤ).indicator (fun _ ↦ (R ^ 3)⁻¹)
  have ha_nonneg : ∀ k : ℤ, 0 ≤ a k := fun k ↦
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (pow_pos hR_pos 3).le) k
  have ha_mem : MemVarSeqSpace p hp a := memVarSeqSpace_indicator_finset p hp K _
  have hp_on_K : ∀ k ∈ K, p k = 3 := fun k hk ↦ by
    dsimp only [p]
    split_ifs with h
    · rfl
    · exact absurd ⟨m, hm1, hk⟩ h
  have hp_on_J : ∀ k ∈ J, p k = 2 := fun k hk ↦ by
    dsimp only [p]
    split_ifs with h
    · exact absurd h (dyadicBlock_not_mem_right_half hk)
    · rfl
  have ha_norm_le : varSeqNorm p hp a ≤ R⁻¹ :=
    dyadicBlock_varSeqNorm_input_le r hp_on_K
  have hM_mem : MemVarSeqSpace p hp (discreteHLMaximal a) :=
    dyadicBlock_memVarSeqSpace_hlMaximal hp_bdd hp_ge2
      (inv_nonneg.mpr (pow_pos hR_pos 3).le) (inv_le_one_of_one_le₀ (one_le_pow₀ hR_ge1))
  have hM_norm_ge : (1 / 2 : ℝ) ≤ varSeqNorm p hp (discreteHLMaximal a) := by
    by_contra hlt
    push Not at hlt
    set κ : ℝ := max (varSeqNorm p hp (discreteHLMaximal a)) (1 / 4)
    have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hκ_lt : κ < 1 / 2 := max_lt hlt (by norm_num)
    have hnorm_le_κ : varSeqNorm p hp (discreteHLMaximal a) ≤ κ := le_max_left _ _
    have hmod_κ : varSeqModular p hp (fun k ↦ discreteHLMaximal a k / κ) ≤ 1 :=
      (varSeqNorm_le_iff hM_mem hκ_pos).1 hnorm_le_κ
    obtain ⟨hsum_κ, htsum_κ⟩ := (varSeqModular_le_one_iff p hp _).1 hmod_κ
    have hsumJ_le : ∑ k ∈ J, |discreteHLMaximal a k / κ| ^ p k ≤ 1 :=
      (hsum_κ.sum_le_tsum J fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans htsum_κ
    have hJ_ne : J.Nonempty := by
      have h4m_pos : (0 : ℤ) < 4 ^ m := pow_pos (by norm_num) m
      exact Finset.nonempty_Icc.mpr (by omega)
    have h4pow : (4 : ℝ) ^ m = R ^ 6 := by
      dsimp only [R, m]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      omega
    have hterm_gt : ∀ k ∈ J, (R ^ 6)⁻¹ < |discreteHLMaximal a k / κ| ^ p k := by
      intro k hk
      have hMk_ge : (1 / 2 : ℝ) * (R ^ 3)⁻¹ ≤ discreteHLMaximal a k :=
        dyadicBlock_hlMaximal_ge_on_right hp_bdd hk
      have hR3_pos : 0 < (R ^ 3)⁻¹ := inv_pos.mpr (pow_pos hR_pos 3)
      have hquot_gt : (R ^ 3)⁻¹ < ((1 / 2 : ℝ) * (R ^ 3)⁻¹) / κ := by
        rw [lt_div_iff₀ hκ_pos]
        nlinarith
      have hval_gt : (R ^ 3)⁻¹ < |discreteHLMaximal a k / κ| := by
        have hlt_div : (R ^ 3)⁻¹ < discreteHLMaximal a k / κ :=
          hquot_gt.trans_le (div_le_div_of_nonneg_right hMk_ge hκ_pos.le)
        exact hlt_div.trans_le (le_abs_self _)
      rw [hp_on_J k hk, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq_eq : (R ^ 6)⁻¹ = ((R ^ 3)⁻¹) ^ 2 := by
        rw [inv_pow]
        congr 1
        ring
      rw [hsq_eq]
      exact pow_lt_pow_left₀ hval_gt hR3_pos.le (by norm_num)
    have h1_lt : (1 : ℝ) < ∑ k ∈ J, |discreteHLMaximal a k / κ| ^ p k := by
      calc
        (1 : ℝ) = R ^ 6 * (R ^ 6)⁻¹ := (mul_inv_cancel₀ (pow_pos hR_pos 6).ne').symm
        _ = (J.card : ℝ) * (R ^ 6)⁻¹ := by rw [card_dyadicBlock_right m, h4pow]
        _ = ∑ _k ∈ J, (R ^ 6)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ k ∈ J, |discreteHLMaximal a k / κ| ^ p k :=
            Finset.sum_lt_sum_of_nonempty hJ_ne hterm_gt
    linarith
  refine ⟨a, ha_nonneg, ha_mem, ?_⟩
  rw [gt_iff_lt]
  rcases le_or_gt C 0 with hC0 | hCpos
  · have hnonpos : C * varSeqNorm p hp a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (varSeqNorm_nonneg p hp a)
    linarith
  · have h2C : 2 * C < R := by
      have : C ≤ max C 0 := le_max_left C 0
      linarith
    have hCR_lt : C * R⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hR_pos]
      linarith
    have hCa_le : C * varSeqNorm p hp a ≤ C * R⁻¹ :=
      mul_le_mul_of_nonneg_left ha_norm_le hCpos.le
    linarith

/-! ### 4. Weak `(p(·), p(·))` Inequality for `M` -/

private lemma memVarSeqSpace_congr_exp {q p : ℤ → ℝ} (hqp : q = p)
    {hq : ∀ n : ℤ, 1 ≤ q n} {hp : ∀ n : ℤ, 1 ≤ p n} {u : ℤ → ℝ} :
    MemVarSeqSpace q hq u ↔ MemVarSeqSpace p hp u := by
  subst hqp
  rfl

private lemma varSeqNorm_congr_exp {q p : ℤ → ℝ} (hqp : q = p)
    {hq : ∀ n : ℤ, 1 ≤ q n} {hp : ∀ n : ℤ, 1 ≤ p n} (u : ℤ → ℝ) :
    varSeqNorm q hq u = varSeqNorm p hp u := by
  subst hqp
  rfl

/-- Weak `(p(·), p(·))` inequality for the uncentered discrete Hardy–Littlewood maximal operator
`M` on `ℓ^{p(·)}(ℤ)`: for all `p ∈ 𝒮` (`1 ≤ p_-`) with `p ∈ LH_∞(ℤ)`, there exists `C > 0` such
that for every `a ∈ ℓ^{p(·)}(ℤ)` and `t > 0`, `t χ_{M a > t} ∈ ℓ^{p(·)}(ℤ)` and
`‖t χ_{M a > t}‖_{ℓ^{p(·)}(ℤ)} ≤ C ‖a‖_{ℓ^{p(·)}(ℤ)}`. -/
theorem hlMaximal_weak_varExp {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      ∀ t : ℝ, 0 < t →
        MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd)
          (Set.indicator {n : ℤ | t < discreteHLMaximal a n} (fun _ ↦ t)) ∧
        varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd)
          (Set.indicator {n : ℤ | t < discreteHLMaximal a n} (fun _ ↦ t)) ≤
          C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  have hαp : (0 : ℝ) * varExpSup p < 1 := by simp only [zero_mul, zero_lt_one]
  obtain ⟨C₀, hC₀_pos, hweak₀⟩ := fractionalMaximal_weak_varExp le_rfl hp_bdd hαp hp_lh
  have hp : ∀ n : ℤ, 1 ≤ p n := one_le_p_of_isBoundedExponent hp_bdd
  refine ⟨9 * C₀, mul_pos (by norm_num) hC₀_pos, fun a ha t ht ↦ ?_⟩
  obtain ⟨hmem₀, hnorm₀⟩ := hweak₀ a ha (t / 9) (by positivity)
  have hset_eq : {n : ℤ | 9 * (t / 9) < discreteFracMaximal 0 a n} =
      {n : ℤ | t < discreteHLMaximal a n} := by
    ext n
    simp only [Set.mem_ofPred_eq, ← discreteHLMaximal_def]
    have h9 : 9 * (t / 9) = t := by ring
    rw [h9]
  rw [hset_eq] at hmem₀ hnorm₀
  set S : Set ℤ := {n : ℤ | t < discreteHLMaximal a n}
  have hmem₁ : MemVarSeqSpace p hp (Set.indicator S (fun _ ↦ (1 : ℝ))) :=
    (memVarSeqSpace_congr_exp (varExpFracConj_zero p)).mp hmem₀
  have hnorm₁ : (t / 9) * varSeqNorm p hp (Set.indicator S (fun _ ↦ (1 : ℝ))) ≤
      C₀ * varSeqNorm p hp a := by
    rwa [varSeqNorm_congr_exp (varExpFracConj_zero p) (hp := hp)] at hnorm₀
  have hind_smul : Set.indicator S (fun _ ↦ t) = t • Set.indicator S (fun _ ↦ (1 : ℝ)) := by
    ext n
    by_cases hn : n ∈ S
    · simp only [Set.indicator_of_mem hn, Pi.smul_apply, smul_eq_mul, mul_one]
    · simp only [Set.indicator_of_notMem hn, Pi.smul_apply, smul_eq_mul, mul_zero]
  rw [hind_smul]
  refine ⟨hmem₁.smul t, ?_⟩
  rw [varSeqNorm_smul, abs_of_pos ht]
  linarith

/-- Supremum formulation of the weak `(p(·), p(·))` inequality for `M`: under `p ∈ 𝒮` and
`p ∈ LH_∞(ℤ)`, there exists `C > 0` such that
`⨆ t > 0, ‖t χ_{M a > t}‖_{ℓ^{p(·)}(ℤ)} ≤ C ‖a‖_{ℓ^{p(·)}(ℤ)}`. -/
theorem hlMaximal_weak_varExp_iSup {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      BddAbove (Set.range fun t : {t : ℝ // 0 < t} ↦
        varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd)
          (Set.indicator {n : ℤ | t.1 < discreteHLMaximal a n} (fun _ ↦ t.1))) ∧
      (⨆ t : {t : ℝ // 0 < t},
        varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd)
          (Set.indicator {n : ℤ | t.1 < discreteHLMaximal a n} (fun _ ↦ t.1))) ≤
        C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  obtain ⟨C, hC, hweak⟩ := hlMaximal_weak_varExp hp_bdd hp_lh
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  have hbound : ∀ t : {t : ℝ // 0 < t},
      varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd)
        (Set.indicator {n : ℤ | t.1 < discreteHLMaximal a n} (fun _ ↦ t.1)) ≤
        C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a :=
    fun t ↦ (hweak a ha t.1 t.2).2
  exact ⟨⟨C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a,
    fun _ ⟨t, ht⟩ ↦ ht ▸ hbound t⟩, ciSup_le hbound⟩

/-- `ℝ≥0∞`-superlevel form of the weak `(p(·), p(·))` inequality for `M` with level sets
`{n : ℤ | ENNReal.ofReal t < discreteHLMaximalENorm a n}`. -/
theorem hlMaximal_weak_varExp_ennreal {p : ℤ → ℝ} (hp_bdd : IsBoundedExponent p)
    (hp_lh : IsLogHolderInfty p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a →
      ∀ t : ℝ, 0 < t →
        MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd)
          (Set.indicator {n : ℤ | ENNReal.ofReal t < discreteHLMaximalENorm a n}
            (fun _ ↦ t)) ∧
        varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd)
          (Set.indicator {n : ℤ | ENNReal.ofReal t < discreteHLMaximalENorm a n}
            (fun _ ↦ t)) ≤
          C * varSeqNorm p (one_le_p_of_isBoundedExponent hp_bdd) a := by
  obtain ⟨C, hC, hweak⟩ := hlMaximal_weak_varExp hp_bdd hp_lh
  refine ⟨C, hC, fun a ha t ht ↦ ?_⟩
  rw [setOf_ofReal_lt_discreteHLMaximalENorm_eq hp_bdd ha ht.le]
  exact hweak a ha t ht

/-! ### 5. Counterexample to `ℓ^{p(·)}(ℤ) ⊂ ℓ^1(ℤ)` When `p_- = 1` -/

/-- The variable exponent `p n = 1` at `n = 0` and `2` otherwise belongs to `𝒮`. -/
theorem isBoundedExponent_ite_zero_one_two :
    IsBoundedExponent (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 2) := by
  rw [isBoundedExponent_iff]
  refine ⟨fun n ↦ ?_, ⟨2, fun _ ⟨n, hn⟩ ↦ ?_⟩⟩
  · split_ifs <;> norm_num
  · rw [← hn]
    dsimp only
    split_ifs <;> norm_num

/-- Counterexample showing that `ℓ^{p(·)}(ℤ)` is not contained in `ℓ^1(ℤ)` when `p_- = 1`:
for `p n = 1` at `n = 0` and `2` for `n ≠ 0`, `p ∈ 𝒮`, `varExpInf p = 1`, and `p ∈ LH_∞(ℤ)`,
while `a n = (1 + |n|)⁻¹` belongs to `ℓ^{p(·)}(ℤ)` but is not `ℓ^1`-summable on `ℤ`. -/
theorem varSeqSpace_not_subset_ell1 :
    let p : ℤ → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 2
    let a : ℤ → ℝ := fun n ↦ (1 + |(n : ℝ)|)⁻¹
    IsBoundedExponent p ∧ varExpInf p = 1 ∧ IsLogHolderInfty p ∧
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent isBoundedExponent_ite_zero_one_two) a ∧
      ¬ Summable (fun n : ℤ ↦ |a n|) := by
  intro p a
  have hp_bdd : IsBoundedExponent p := isBoundedExponent_ite_zero_one_two
  have hp_inf : varExpInf p = 1 := by
    refine le_antisymm ?_ (one_le_varExpInf hp_bdd)
    simpa only [p, ↓reduceIte] using varExpInf_le hp_bdd 0
  have hp_lh : IsLogHolderInfty p := by
    rw [isLogHolderInfty_iff]
    refine ⟨1, 2, isLogHolderInftyWith_iff.mpr ⟨zero_lt_one, zero_lt_two, fun n ↦ ?_⟩⟩
    have hlog_pos : 0 < Real.log (Real.exp 1 + |(n : ℝ)|) := by
      have h1 : 1 ≤ Real.log (Real.exp 1 + |(n : ℝ)|) := by
        nth_rw 1 [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg _))
      exact zero_lt_one.trans_le h1
    dsimp only [p]
    split_ifs with hn
    · subst hn
      simp only [Int.cast_zero, abs_zero, add_zero, Real.log_exp, div_one]
      norm_num
    · rw [sub_self, abs_zero]
      exact div_nonneg zero_le_one hlog_pos.le
  have ha_mem : MemVarSeqSpace p (one_le_p_of_isBoundedExponent hp_bdd) a := by
    rw [memVarSeqSpace_iff_summable_rpow hp_bdd]
    have hq_bdd : IsBoundedExponent (fun _ : ℤ ↦ (2 : ℝ)) := isBoundedExponent_const one_le_two
    have hq_inf : 1 < varExpInf (fun _ : ℤ ↦ (2 : ℝ)) := by
      rw [varExpInf_def]
      exact lt_of_lt_of_le one_lt_two
        (le_csInf (Set.range_nonempty _) fun _ ⟨_, hk⟩ ↦ hk ▸ le_rfl)
    have ha_mem2 := memVarSeqSpace_inv_one_add_abs_of_one_lt_varExpInf
      (hp := one_le_p_of_isBoundedExponent hq_bdd) hq_bdd hq_inf
    have ha_sum2 : Summable (fun n : ℤ ↦ |a n| ^ (2 : ℝ)) :=
      (memVarSeqSpace_iff_summable_rpow hq_bdd a).1 ha_mem2
    have hdiff_sum : Summable (fun n : ℤ ↦ |a n| ^ p n - |a n| ^ (2 : ℝ)) := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
      dsimp only [p]
      split_ifs with h
      · exact absurd h hn0
      · ring
    exact (ha_sum2.add hdiff_sum).congr fun n ↦ by ring
  have ha_not_l1 : ¬ Summable (fun n : ℤ ↦ |a n|) := by
    intro hsum
    have hnat : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine (hsum.comp_injective Nat.cast_injective).congr fun k ↦ ?_
      dsimp only [Function.comp_apply, a]
      rw [Int.cast_natCast]
      have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      rw [hk_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      push_cast
      ring_nf
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hnat)
  exact ⟨hp_bdd, hp_inf, hp_lh, ha_mem, ha_not_l1⟩

/-! ### 6. Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain witness for `hlMaximal_strong_varExp`: the non-constant `LH_∞(ℤ)` exponent
`p n = 2 + (log (e + |n|))⁻¹` and nonzero sequence `a n = (1 + |n|)⁻¹` satisfy all hypotheses of
`hlMaximal_strong_varExp`. -/
theorem hlMaximal_strong_varExp_nonvacuity :
    let p : ℤ → ℝ := fun n ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹
    let a : ℤ → ℝ := fun n ↦ (1 + |(n : ℝ)|)⁻¹
    IsBoundedExponent p ∧ 1 < varExpInf p ∧ IsLogHolderInfty p ∧
      MemVarSeqSpace p (one_le_p_of_isBoundedExponent isBoundedExponent_two_add_inv_log) a ∧
      a ≠ 0 := by
  obtain ⟨-, hp_bdd, hinf, -, hp_lh, ha_mem, hne⟩ := fractionalMaximal_strong_varExp_nonvacuity
  exact ⟨hp_bdd, hinf, hp_lh, ha_mem, hne⟩

/-- Endpoint `p_- = 1` intended-domain witness for `hlMaximal_weak_varExp`: the non-constant
`LH_∞(ℤ)` exponent `p n = 1 + (1 + |n|)⁻¹` with `varExpInf p = 1` and nonzero sequence
`a = Pi.single 0 1` satisfy all hypotheses of `hlMaximal_weak_varExp`. -/
theorem hlMaximal_weak_varExp_nonvacuity_inf_one :
    let p : ℤ → ℝ := fun n ↦ 1 + (1 + |(n : ℝ)|)⁻¹
    let a : ℤ → ℝ := Pi.single 0 1
    IsBoundedExponent p ∧ varExpInf p = 1 ∧ IsLogHolderInfty p ∧
      MemVarSeqSpace p
        (one_le_p_of_isBoundedExponent sak_lem_LH_infty_counterexample_inf_one.1) a ∧
      a ≠ 0 := by
  obtain ⟨-, hp_bdd, hp_inf, -, hp_lh, ha_mem, hne⟩ :=
    fractionalMaximal_weak_varExp_nonvacuity_inf_one
  exact ⟨hp_bdd, hp_inf, hp_lh, ha_mem, hne⟩

end Papers.arxiv_2204_04331
