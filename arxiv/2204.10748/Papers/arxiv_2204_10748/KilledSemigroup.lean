/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10748.Defs
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.GroundStatePositivity
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Killed Semigroup Contraction and QSD Relaxation

This module formalizes Section 1.3 (`\label{QSD}`, lines 306–337) of Chazottes–Collet–Méléard
(`arXiv:2204.10748v1`), building on the ground-state bounds, QSD measure $\nu^{(K)}$, and spectral
semigroup $S_t^{(K)}$ in `Papers.«arxiv-2204.10748».GroundStatePositivity`:

* Positivity preservation (`killedSemigroupOp_nonneg`), sub-Markovianity
  (`killedSemigroupOp_constOnePi_le`), and conditional Jensen inequality
  (`killedSemigroupOp_jensen`) for $(S_t^{(K)})_{t \ge 0}$ via resolvents;
* Weighted $L^2$ equivalence infrastructure (`norm_sq_piMeasure_eq_tsum`,
  `weightedMeasureEquivPi`, `toFunPi_weightedMeasureEquivPi`) and topological equivalence
  $L^2(\nu^{(K)}) \simeq_L L^2(\pi^{(K)})$ (`qsdEquivPi`);
* The $C_0$-contraction semigroup `killedSemigroupQsd` on $L^2(\nu^{(K)})$ with exponential decay
  bound $\|S_t^{(K)}\|_{L^2(\nu^{(K)})} \le e^{-\rho_0^{(K)} t / 2}$
  (`norm_killedSemigroupQsd_le`).

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_nonneg`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_constOnePi_le`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupOp_jensen`: resolvent-based Markovian
  and Jensen properties of $(S_t^{(K)})_{t \ge 0}$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.norm_sq_piMeasure_eq_tsum`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.weightedMeasureEquivPi`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.toFunPi_weightedMeasureEquivPi`: weighted $L^2$
  equivalence API shared with `Papers.«arxiv-2204.10748».QProcess`.
* `Papers.«arxiv-2204.10748».BirthDeathRates.toFunPiQsd`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.norm_sq_qsdMeasure_eq_tsum`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.qsdEquivPi`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.toFunPi_qsdEquivPi`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.toFunPiQsd_qsdEquivPi_symm`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.killedSemigroupQsd`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.norm_killedSemigroupQsd_le`: $L^2(\nu^{(K)})$
  contraction semigroup and decay rate $\rho_0^{(K)} / 2$.

## Source correspondence

* Section 1.3 (`\label{QSD}`, lines 306–337): `BirthDeathRates.killedSemigroupOp_nonneg`,
  `BirthDeathRates.killedSemigroupOp_constOnePi_le`, `BirthDeathRates.killedSemigroupOp_jensen`,
  `BirthDeathRates.qsdEquivPi`, `BirthDeathRates.killedSemigroupQsd`,
  `BirthDeathRates.norm_killedSemigroupQsd_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal
open scoped Papers.arxiv_2204_10748

namespace Papers.arxiv_2204_10748

section LocalHelpers

private def pnatOfNatK (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

private def natEquivPNatK : ℕ ≃ ℕ+ where
  toFun := pnatOfNatK
  invFun n := (n : ℕ) - 1
  left_inv k := by simp [pnatOfNatK]
  right_inv n := PNat.eq (Nat.sub_add_cancel n.pos)

private lemma pnat_add_one_sub_oneK (n : ℕ+) : (n + 1) - 1 = n := by
  apply PNat.eq
  have h1 : (1 : ℕ+) < n + 1 := Subtype.coe_lt_coe.mp (Nat.lt_succ_of_le n.pos)
  simp only [PNat.sub_coe, h1, ↓reduceIte]; change ((n : ℕ) + 1) - 1 = (n : ℕ); omega

private lemma tsum_pnat_eq_tsum_natK {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ+ → E) : ∑' n : ℕ+, f n = ∑' k : ℕ, f (pnatOfNatK k) :=
  (natEquivPNatK.tsum_eq f).symm

private lemma summable_pnat_iff_natK {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ+ → E} : Summable f ↔ Summable (fun k : ℕ ↦ f (pnatOfNatK k)) :=
  (natEquivPNatK.summable_iff (f := f)).symm

private lemma tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑' j : ℕ, f (j + n)) atTop (𝓝 0) := by
  have hsub : (fun n : ℕ ↦ ∑' j : ℕ, f (j + n)) =
      fun n : ℕ ↦ (∑' j : ℕ, f j) - ∑ j ∈ Finset.range n, f j :=
    funext fun n ↦ eq_sub_of_add_eq' (hf.sum_add_tsum_nat_add n)
  rw [hsub, ← sub_self (∑' j : ℕ, f j)]
  exact Tendsto.sub tendsto_const_nhds hf.hasSum.tendsto_sum_nat

private lemma memℓp_two_iff_summable_norm_sqK {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private def lpRePart {ι : Type*} (x : lp (fun _ : ι ↦ ℂ) 2) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨fun i ↦ ((x i).re : ℂ), by
    change Memℓp (fun i : ι ↦ ((x i).re : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum : Summable (fun i : ι ↦ ‖x i‖ ^ 2) :=
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable.congr
        fun i ↦ by simp [ENNReal.toReal_ofNat]
    exact hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ by
      simpa [Complex.norm_real] using
        pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (x i)) 2⟩

end LocalHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

private lemma piMeasure_eq_dwm (K : ℕ+) :
    R.piMeasure K = discreteWeightMeasure (R.piWeight K) := by
  ext s hs
  rw [R.piMeasure_def K, withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count,
    discreteWeightMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n ∈ s
  · simp [Set.indicator_of_mem hn, Measure.dirac_apply_of_mem hn]
  · simp [Set.indicator_of_notMem hn, Measure.dirac_apply' _ hs]

private lemma psiVec_zero_conj_eq_re (K : ℕ+) (n : ℕ+) :
    starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) = ((R.toFunPi K (R.psiVec K 0) n).re : ℂ) :=
  Complex.ext (by simp) (by simp [R.toFunPi_psiVec_im_eq_zero K 0 n])

/-! ### 1. Positivity, Sub-Markovianity, and Conditional Jensen Inequality for $S_t^{(K)}$ -/

section KilledSemigroupProperties

private lemma ofReal_mem_opLK_resolventSet (K : ℕ+) {α : ℝ} (hα : 0 < α) :
    (α : ℂ) ∈ (R.opLK K).resolventSet := by
  by_contra hnot; have hspec := ((R.opLK K).mem_spectrum_iff (α : ℂ)).mpr hnot
  rw [R.opLK_spectrum_eq_range K] at hspec; rcases hspec with ⟨j, hj⟩
  have hre := congrArg Complex.re hj; simp at hre; linarith [R.rhoSeq_pos K j]

private lemma psiBasis_repr_resolvent_opLK (K : ℕ+) {α : ℝ} (hα : 0 < α)
    (f : Lp ℂ 2 (R.piMeasure K)) (j : ℕ) :
    ((R.psiBasis K).repr ((R.opLK K).resolvent (α : ℂ) f)) j =
      ((α + R.rhoSeq K j : ℝ) : ℂ)⁻¹ * ((R.psiBasis K).repr f) j := by
  have hres := R.ofReal_mem_opLK_resolventSet K hα
  let u : (R.opLK K).domain :=
    ⟨(R.opLK K).resolvent (α : ℂ) f, LinearPMap.resolvent_mem_domain hres f⟩
  have hinner := congrArg (fun w : Lp ℂ 2 (R.piMeasure K) ↦ ⟪R.psiVec K j, w⟫_ℂ)
    (LinearPMap.smul_sub_apply_resolvent hres f)
  rw [inner_sub_right, inner_smul_right,
    ← (R.isSelfAdjoint_opLK K).isFormalAdjoint ⟨R.psiVec K j, R.psiVec_mem_opLK_domain K j⟩ u,
    R.opLK_psiVec K j, inner_smul_left, map_neg, Complex.conj_ofReal] at hinner
  have hne : ((α + R.rhoSeq K j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (add_pos hα (R.rhoSeq_pos K j)).ne'
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, R.psiBasis_apply]
  refine (eq_inv_mul_iff_mul_eq₀ hne).mpr ?_; push_cast; linear_combination hinner

/-- **Resolvent positivity for $L_K$**: for $\alpha > 0$ and $f \in L^2(\pi^{(K)})$ with
$f(n) \in [0, \infty)$ for all $n$, $u = (\alpha - L_K)^{-1} f$ satisfies $u(n) \in [0, \infty)$. -/
private theorem resolvent_opLK_nonneg (K : ℕ+) {α : ℝ} (hα : 0 < α)
    {f : Lp ℂ 2 (R.piMeasure K)} (hf_im : ∀ n : ℕ+, (R.toFunPi K f n).im = 0)
    (hf_re : ∀ n : ℕ+, 0 ≤ (R.toFunPi K f n).re) :
    (∀ n : ℕ+, (R.toFunPi K ((R.opLK K).resolvent (α : ℂ) f) n).im = 0) ∧
      (∀ n : ℕ+, 0 ≤ (R.toFunPi K ((R.opLK K).resolvent (α : ℂ) f) n).re) := by
  have hres := R.ofReal_mem_opLK_resolventSet K hα
  let u : (R.opLK K).domain :=
    ⟨(R.opLK K).resolvent (α : ℂ) f, LinearPMap.resolvent_mem_domain hres f⟩
  have hu_eq : ∀ n : ℕ+, (α : ℂ) * R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) n -
      R.formalLKB K (R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K))) n = R.toFunPi K f n := fun n ↦ by
    have h1 := congrArg (fun w : Lp ℂ 2 (R.piMeasure K) ↦ R.toFunPi K w n)
      (LinearPMap.smul_sub_apply_resolvent hres f)
    change R.toFunPi K ((α : ℂ) • (u : Lp ℂ 2 (R.piMeasure K)) - R.opLK K u) n = _ at h1
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, R.toFunPi_add, R.toFunPi_smul, R.toFunPi_smul,
      R.toFunPi_opLK] at h1; linear_combination h1
  have hu_im : ∀ n : ℕ+, (R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) n).im = 0 := by
    let r : ℕ+ → ℝ := fun n ↦
      Real.sqrt (R.piWeight K n) * (R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) n).im
    have hsum_r : Summable (fun n : ℕ+ ↦ r n ^ 2) :=
      (memℓp_two_iff_summable_norm_sqK.mp
        (lp.memℓp ((R.piSqrtEquiv K).symm (u : Lp ℂ 2 (R.piMeasure K))))).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) fun n ↦ by
          dsimp only [r]; rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
            ← sq_abs (R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) n).im]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2) (sq_nonneg _)
    have heq_r : ∀ n : ℕ+, R.formalLK K (fun m ↦ (r m : ℂ)) n = ((α * r n : ℝ) : ℂ) := fun n ↦ by
      rw [show (fun m : ℕ+ ↦ (r m : ℂ)) = fun m : ℕ+ ↦ (Real.sqrt (R.piWeight K m) : ℂ) *
        ((R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) m).im : ℂ) from
        funext fun m ↦ Complex.ofReal_mul _ _, R.formalLK_sqrt_piWeight_mul]
      have him := congrArg Complex.im (hu_eq n)
      rw [hf_im n, Complex.sub_im, Complex.im_ofReal_mul, sub_eq_zero, R.formalLKB_def] at him
      have hLKB :
          R.formalLKB K (fun m ↦ ((R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) m).im : ℂ)) n =
          ((α * (R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) n).im : ℝ) : ℂ) := by
        rw [R.formalLKB_def]; apply Complex.ext
        · split_ifs at him ⊢ <;>
            simpa only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
              Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul,
              Complex.zero_im] using him.symm
        · split_ifs <;> simp [Complex.add_im, Complex.sub_im]
      rw [hLKB]; dsimp only [r]; push_cast; ring
    let v : l2Seq := ⟨fun n ↦ (r n : ℂ), memℓp_two_iff_summable_norm_sqK.mpr (by
      simpa [Complex.norm_real] using hsum_r)⟩
    have hv_dom : v ∈ (R.calLK K).domain := by
      rw [R.mem_calLK_domain_iff, memℓp_two_iff_summable_norm_sqK]
      exact (hsum_r.mul_left (α ^ 2)).congr fun n ↦ by
        change α ^ 2 * r n ^ 2 = ‖R.formalLK K (fun m ↦ (r m : ℂ)) n‖ ^ 2
        rw [heq_r n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hv_eig : R.calLK K ⟨v, hv_dom⟩ = (α : ℂ) • v := by
      ext n; rw [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      change R.formalLK K (fun m ↦ (r m : ℂ)) n = _; rw [heq_r n, Complex.ofReal_mul]
    have hnot_spec : (α : ℂ) ∉ (R.calLK K).spectrum := by
      rw [R.calLK_spectrum_eq K]; rintro ⟨j, hj⟩
      have hre := congrArg Complex.re hj; simp at hre; linarith [R.rhoSeq_pos K j]
    have hv0 := LinearPMap.eq_zero_of_apply_eq_smul
      (not_not.mp ((R.calLK K).mem_spectrum_iff (α : ℂ) |>.not.mp hnot_spec)) ⟨v, hv_dom⟩ hv_eig
    intro n; have hvn : (r n : ℂ) = 0 := congrArg (fun w : (R.calLK K).domain ↦ (w : l2Seq) n) hv0
    exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hvn)).resolve_left
      (Real.sqrt_pos.mpr (R.piWeight_pos K n)).ne'
  refine ⟨hu_im, fun n₀ ↦ ?_⟩; by_contra hneg; push Not at hneg
  let g : ℕ+ → ℝ := fun n ↦ (R.toFunPi K (u : Lp ℂ 2 (R.piMeasure K)) n).re
  let Δ : ℕ+ → ℝ := fun n ↦ R.lambdaRate K n * R.piWeight K n * (g (n + 1) - g n)
  have hg_ineq : ∀ n : ℕ+, R.lambdaRate K n * (g (n + 1) - g n) +
      R.muRate K n * ((if 1 < n then g (n - 1) else 0) - g n) ≤ α * g n := fun n ↦ by
    have hre := congrArg Complex.re (hu_eq n); rw [R.formalLKB_def] at hre
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at hre
    have hf_nn := hf_re n
    split_ifs at hre ⊢ <;> (try simp only [Complex.zero_re] at hre) <;>
      dsimp only [g] at hre ⊢ <;> linarith
  have hΔ1 : Δ 1 ≤ (α * R.piWeight K 1 + 1) * g 1 := by
    have h := mul_le_mul_of_nonneg_left (hg_ineq 1) (R.piWeight_pos K 1).le
    simp only [lt_irrefl, ↓reduceIte, zero_sub, mul_neg] at h
    have hmp := R.muRate_one_mul_piWeight_one K; dsimp only [Δ, g] at h ⊢
    have hmul : R.piWeight K 1 * (R.muRate K 1 * g 1) = g 1 := by
      rw [← mul_assoc, mul_comm (R.piWeight K 1), hmp, one_mul]
    linarith
  have hΔsucc : ∀ n : ℕ+, Δ (n + 1) ≤ Δ n + α * R.piWeight K (n + 1) * g (n + 1) := fun n ↦ by
    have h1lt : 1 < n + 1 := Subtype.coe_lt_coe.mp (Nat.lt_succ_of_le n.pos)
    have h := mul_le_mul_of_nonneg_left (hg_ineq (n + 1)) (R.piWeight_pos K (n + 1)).le
    simp only [h1lt, ↓reduceIte, pnat_add_one_sub_oneK] at h
    have hbal := R.lambdaRate_mul_piWeight K n; dsimp only [Δ, g] at h ⊢
    have hmul : R.piWeight K (n + 1) * (R.muRate K (n + 1) * (g n - g (n + 1))) =
        -(R.lambdaRate K n * R.piWeight K n * (g (n + 1) - g n)) := by
      dsimp only [g]; rw [← mul_assoc, mul_comm (R.piWeight K (n + 1)), ← hbal]; ring
    dsimp only [g] at hmul; linarith
  have hex_neg_Δ : ∃ n₁ : ℕ+, g n₁ < 0 ∧ Δ n₁ < 0 := by
    have hind0 : ∀ m : ℕ, g (pnatOfNatK m) < 0 → ∃ n₁ : ℕ+, g n₁ < 0 ∧ Δ n₁ < 0 := fun m ↦ by
      induction m with
      | zero =>
        intro hg1; have h1 : pnatOfNatK 0 = 1 := rfl; rw [h1] at hg1
        have hc : 0 < α * R.piWeight K 1 + 1 := by positivity [R.piWeight_pos K 1]
        exact ⟨1, hg1, lt_of_le_of_lt hΔ1 (mul_neg_of_pos_of_neg hc hg1)⟩
      | succ m ih =>
        intro hgm1; by_cases hΔ : Δ (pnatOfNatK (m + 1)) < 0
        · exact ⟨pnatOfNatK (m + 1), hgm1, hΔ⟩
        · push Not at hΔ; have hp : pnatOfNatK (m + 1) = pnatOfNatK m + 1 := rfl
          have hΔm := hΔsucc (pnatOfNatK m); rw [← hp] at hΔm
          have := mul_neg_of_pos_of_neg
            (mul_pos hα (R.piWeight_pos K (pnatOfNatK (m + 1)))) hgm1
          have hΔm_pos : 0 < Δ (pnatOfNatK m) := by linarith
          have hc := mul_pos (R.lambdaRate_pos K (pnatOfNatK m)) (R.piWeight_pos K (pnatOfNatK m))
          have hgm_lt : g (pnatOfNatK m) < g (pnatOfNatK (m + 1)) := by
            rw [hp]; dsimp only [Δ, g] at hΔm_pos ⊢; nlinarith
          exact ih (by linarith)
    exact hind0 ((n₀ : ℕ) - 1) (by
      rwa [show pnatOfNatK ((n₀ : ℕ) - 1) = n₀ from PNat.eq (Nat.sub_add_cancel n₀.pos)])
  obtain ⟨n₁, hgn₁, hΔn₁⟩ := hex_neg_Δ
  let δ : ℝ := -Δ n₁; have hδ_pos : 0 < δ := neg_pos.mpr hΔn₁
  have hind : ∀ k : ℕ, g (pnatOfNatK ((n₁ : ℕ) - 1 + k)) ≤ g n₁ ∧
      Δ (pnatOfNatK ((n₁ : ℕ) - 1 + k)) ≤ -δ := fun k ↦ by
    induction k with
    | zero =>
      rw [show pnatOfNatK ((n₁ : ℕ) - 1 + 0) = n₁ from
        PNat.eq (by change ((n₁ : ℕ) - 1 + 0) + 1 = (n₁ : ℕ); have := n₁.pos; omega)]
      exact ⟨le_rfl, by dsimp only [δ]; linarith⟩
    | succ k ih =>
      let m : ℕ+ := pnatOfNatK ((n₁ : ℕ) - 1 + k)
      rw [show pnatOfNatK ((n₁ : ℕ) - 1 + (k + 1)) = m + 1 from
        PNat.eq (by change ((n₁ : ℕ) - 1 + (k + 1)) + 1 = ((n₁ : ℕ) - 1 + k + 1) + 1; omega)]
      have hc := mul_pos (R.lambdaRate_pos K m) (R.piWeight_pos K m)
      have hdiff : g (m + 1) - g m < 0 := by
        have : Δ m = R.lambdaRate K m * R.piWeight K m * (g (m + 1) - g m) := rfl; nlinarith [ih.2]
      have := mul_neg_of_pos_of_neg (mul_pos hα (R.piWeight_pos K (m + 1))) (by linarith [ih.1])
      have := hΔsucc m; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have hlower : ∀ k : ℕ, let m : ℕ+ := pnatOfNatK ((n₁ : ℕ) - 1 + k)
      δ ^ 2 / (R.lambdaRate K m * R.muRate K (m + 1) * R.piWeight K m) ≤
        R.piWeight K (m + 1) * g (m + 1) ^ 2 := fun k ↦ by
    dsimp only; let m : ℕ+ := pnatOfNatK ((n₁ : ℕ) - 1 + k); obtain ⟨hgm, hΔm⟩ := hind k
    have hc := mul_pos (R.lambdaRate_pos K m) (R.piWeight_pos K m)
    have hgm1_le : g (m + 1) ≤ -δ / (R.lambdaRate K m * R.piWeight K m) := by
      rw [le_div_iff₀ hc]
      have hΔ_eq : Δ m = R.lambdaRate K m * R.piWeight K m * (g (m + 1) - g m) := rfl
      have hgm_neg : R.lambdaRate K m * R.piWeight K m * g m < 0 :=
        mul_neg_of_pos_of_neg hc (lt_of_le_of_lt hgm hgn₁)
      linarith
    have hneg_le : δ / (R.lambdaRate K m * R.piWeight K m) ≤ -g (m + 1) := by
      have : -(-δ / (R.lambdaRate K m * R.piWeight K m)) =
          δ / (R.lambdaRate K m * R.piWeight K m) := by ring
      linarith
    have hsq : (δ / (R.lambdaRate K m * R.piWeight K m)) ^ 2 ≤ g (m + 1) ^ 2 :=
      (pow_le_pow_left₀ (div_nonneg hδ_pos.le hc.le) hneg_le 2).trans_eq (neg_sq _)
    have hident : R.piWeight K (m + 1) * (δ / (R.lambdaRate K m * R.piWeight K m)) ^ 2 =
        δ ^ 2 / (R.lambdaRate K m * R.muRate K (m + 1) * R.piWeight K m) := by
      rw [R.piWeight_succ K m]; field_simp [(R.lambdaRate_pos K m).ne',
        (R.muRate_pos K (m + 1)).ne', (R.piWeight_pos K m).ne']
    exact hident ▸ mul_le_mul_of_nonneg_left hsq (R.piWeight_pos K (m + 1)).le
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  obtain ⟨M₀, hM₀, q, hq, _, hbd_off⟩ :=
    R.exists_rate_mul_pow_le_of_lt_one K (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp R.tendsto_b_div_d) (1 / 4) (by norm_num)
  let N_q : ℕ := Nat.ceil (max M₁ 0 * K) + 1
  have hpi_q : ∀ j : ℕ, R.piWeight K (pnatOfNatK (j + N_q)) ≤
      R.piWeight K (pnatOfNatK N_q) * (1 / 4 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      let m : ℕ+ := pnatOfNatK (j + N_q)
      rw [show pnatOfNatK ((j + 1) + N_q) = m + 1 from
        PNat.eq (by change (j + 1 + N_q) + 1 = (j + N_q + 1) + 1; omega),
        R.piWeight_succ K m, mul_div_assoc, mul_comm]
      have hm1_le : (m : ℝ) ≤ ((m + 1 : ℕ+) : ℝ) := by
        simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ+) : ℝ) / K :=
        div_pos (Nat.cast_pos.mpr (m + 1).pos) hKpos
      have hm := hM₁ (((m + 1 : ℕ+) : ℝ) / K) (le_trans (le_max_left M₁ 0)
        (((le_div_iff₀ hKpos).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by
          change Nat.ceil (max M₁ 0 * K) ≤ j + (Nat.ceil (max M₁ 0 * K) + 1) + 1; omega)))).trans
          (div_le_div_of_nonneg_right hm1_le hKpos.le)))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_pos (R.b_pos hm1_pos) (R.d_pos hm1_pos)).le] at hm
      have hrat : R.lambdaRate K m / R.muRate K (m + 1) ≤ 1 / 4 := by
        rw [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']
        exact (div_le_div_of_nonneg_right (R.b_mono (div_nonneg (Nat.cast_nonneg _) hKpos.le)
          hm1_pos.le (div_le_div_of_nonneg_right hm1_le hKpos.le)) (R.d_pos hm1_pos).le).trans hm.le
      exact (mul_le_mul hrat ih (R.piWeight_pos K m).le (by norm_num)).trans_eq
        (by rw [pow_succ]; ring)
  let C_bd : ℝ := M₀ ^ 2 * (4 : ℝ) ^ (N_q + 1) * R.piWeight K (pnatOfNatK N_q)
  have hC_pos : 0 < C_bd := by have := R.piWeight_pos K (pnatOfNatK N_q); positivity
  have hprod_le : ∀ j : ℕ, let m : ℕ+ := pnatOfNatK (j + N_q)
      R.lambdaRate K m * R.muRate K (m + 1) * R.piWeight K m ≤ C_bd := fun j ↦ by
    dsimp only; let m : ℕ+ := pnatOfNatK (j + N_q)
    have hlm_sqrt :
        Real.sqrt (R.lambdaRate K m * R.muRate K (m + 1)) ≤ M₀ * (2 : ℝ) ^ (m : ℕ) := by
      calc Real.sqrt (R.lambdaRate K m * R.muRate K (m + 1))
          = (Real.sqrt (R.lambdaRate K m * R.muRate K (m + 1)) * (1 / 2 : ℝ) ^ (m : ℕ)) *
              (2 : ℝ) ^ (m : ℕ) := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ (M₀ * q ^ (m : ℕ)) * (2 : ℝ) ^ (m : ℕ) :=
            mul_le_mul_of_nonneg_right (hbd_off m) (by positivity)
        _ ≤ M₀ * (2 : ℝ) ^ (m : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM₀.le (pow_le_one₀ hq.1.le hq.2.le))
              (pow_nonneg (by norm_num) _)
    have hlm_le : R.lambdaRate K m * R.muRate K (m + 1) ≤ M₀ ^ 2 * (4 : ℝ) ^ (m : ℕ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlm_sqrt 2
      rw [Real.sq_sqrt (mul_pos (R.lambdaRate_pos K m) (R.muRate_pos K (m + 1))).le, mul_pow,
        ← pow_mul, mul_comm (m : ℕ) 2, pow_mul] at hsq; norm_num at hsq; exact hsq
    have hcancel : (4 : ℝ) ^ (m : ℕ) * (1 / 4 : ℝ) ^ j = (4 : ℝ) ^ (N_q + 1) := by
      rw [show (m : ℕ) = (N_q + 1) + j by change j + N_q + 1 = N_q + 1 + j; omega,
        pow_add, mul_assoc, ← mul_pow]; norm_num
    exact (mul_le_mul hlm_le (hpi_q j) (R.piWeight_pos K m).le (by positivity)).trans_eq
      (by dsimp only [C_bd]; rw [← hcancel]; ring)
  have hsum_u : Summable (fun m : ℕ+ ↦ R.piWeight K m * g m ^ 2) :=
    (memℓp_two_iff_summable_norm_sqK.mp
      (lp.memℓp ((R.piSqrtEquiv K).symm (u : Lp ℂ 2 (R.piMeasure K))))).of_nonneg_of_le
      (fun m ↦ mul_nonneg (R.piWeight_pos K m).le (sq_nonneg _)) fun m ↦ by
        rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (R.piWeight_pos K m).le,
          ← sq_abs]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) (R.piWeight_pos K m).le
  have htend_u : Tendsto (fun j : ℕ ↦ R.piWeight K (pnatOfNatK (j + (N_q + (n₁ : ℕ))) + 1) *
      g (pnatOfNatK (j + (N_q + (n₁ : ℕ))) + 1) ^ 2) atTop (𝓝 0) := by
    have hnat := (summable_pnat_iff_natK.mp hsum_u).tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hnat
    exact (hnat.comp (tendsto_add_atTop_nat (N_q + (n₁ : ℕ) + 1))).congr fun j ↦ by
      simp only [Function.comp_apply, show pnatOfNatK (j + (N_q + (n₁ : ℕ) + 1)) =
        pnatOfNatK (j + (N_q + (n₁ : ℕ))) + 1 from
        PNat.eq (by change j + (N_q + (n₁ : ℕ) + 1) + 1 = (j + (N_q + (n₁ : ℕ)) + 1) + 1; omega)]
  have hge_C : ∀ j : ℕ, δ ^ 2 / C_bd ≤
      R.piWeight K (pnatOfNatK (j + (N_q + (n₁ : ℕ))) + 1) *
        g (pnatOfNatK (j + (N_q + (n₁ : ℕ))) + 1) ^ 2 := fun j ↦ by
    have hn₁_pos := n₁.pos; have hl := hlower (j + N_q + 1); dsimp only at hl
    rw [show (n₁ : ℕ) - 1 + (j + N_q + 1) = j + (N_q + (n₁ : ℕ)) by omega] at hl
    have hp := hprod_le (j + (n₁ : ℕ)); dsimp only at hp
    rw [show (j + (n₁ : ℕ)) + N_q = j + (N_q + (n₁ : ℕ)) by omega] at hp
    exact (div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (mul_pos (R.lambdaRate_pos K _) (R.muRate_pos K _)) (R.piWeight_pos K _))
      hp).trans hl
  exact (div_pos (sq_pos_of_pos hδ_pos) hC_pos).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend_u (Eventually.of_forall hge_C))

private theorem smul_resolvent_opLK_constOnePi_le (K : ℕ+) {α : ℝ} (hα : 0 < α) (n : ℕ+) :
    (R.toFunPi K ((α : ℂ) • (R.opLK K).resolvent (α : ℂ) (R.constOnePi K)) n).re ≤ 1 := by
  have hres := R.ofReal_mem_opLK_resolventSet K hα
  let u : (R.opLK K).domain := ⟨(R.opLK K).resolvent (α : ℂ) (R.constOnePi K),
    LinearPMap.resolvent_mem_domain hres (R.constOnePi K)⟩
  let d : (R.opLK K).domain := ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩ - (α : ℂ) • u
  have hd_eq : (α : ℂ) • (d : Lp ℂ 2 (R.piMeasure K)) - R.opLK K d =
      -(R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩) := by
    have h1 : R.opLK K d = R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩ -
        (α : ℂ) • R.opLK K u := by
      change (R.opLK K).toFun (⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩ - (α : ℂ) • u) = _
      rw [map_sub, map_smul, LinearPMap.toFun_eq_coe, LinearPMap.toFun_eq_coe]
    have h2 : (α : ℂ) • ((α : ℂ) • (u : Lp ℂ 2 (R.piMeasure K))) - (α : ℂ) • R.opLK K u =
        (α : ℂ) • R.constOnePi K := by
      rw [← smul_sub, LinearPMap.smul_sub_apply_resolvent hres (R.constOnePi K)]
    change (α : ℂ) • (R.constOnePi K - (α : ℂ) • (u : Lp ℂ 2 (R.piMeasure K))) - R.opLK K d = _
    rw [h1, smul_sub, ← h2]; abel
  have hd_res : (d : Lp ℂ 2 (R.piMeasure K)) =
      (R.opLK K).resolvent (α : ℂ) (-(R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩)) :=
    (hd_eq ▸ LinearPMap.resolvent_smul_sub_apply hres d).symm
  have hneg_eq : (-(R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩)) =
      (-1 : ℂ) • R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩ := by simp
  obtain ⟨_, hd_nonneg⟩ := R.resolvent_opLK_nonneg K hα
    (f := -(R.opLK K ⟨R.constOnePi K, R.constOnePi_mem_opLK_domain K⟩))
    (fun m ↦ by rw [hneg_eq, R.toFunPi_smul, R.toFunPi_opLK_constOnePi]; split_ifs <;> simp)
    (fun m ↦ by
      rw [hneg_eq, R.toFunPi_smul, R.toFunPi_opLK_constOnePi]
      split_ifs <;> simp [(R.muRate_pos K 1).le])
  have hdn : 0 ≤ (R.toFunPi K (d : Lp ℂ 2 (R.piMeasure K)) n).re := hd_res ▸ hd_nonneg n
  have hd_val : R.toFunPi K (d : Lp ℂ 2 (R.piMeasure K)) n =
      1 - R.toFunPi K ((α : ℂ) • (u : Lp ℂ 2 (R.piMeasure K))) n := by
    change R.toFunPi K (R.constOnePi K - (α : ℂ) • (u : Lp ℂ 2 (R.piMeasure K))) n = _
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, R.toFunPi_add, R.toFunPi_smul, R.toFunPi_constOnePi]; ring
  rw [hd_val, Complex.sub_re, Complex.one_re] at hdn; dsimp only [u] at hdn; linarith

private noncomputable def resolventApprox (K : ℕ+) (t : ℝ) (m : ℕ) :
    Lp ℂ 2 (R.piMeasure K) →L[ℂ] Lp ℂ 2 (R.piMeasure K) :=
  (((m + 1 : ℝ) / t : ℝ) : ℂ) • (R.opLK K).resolvent (((m + 1 : ℝ) / t : ℝ) : ℂ)

private theorem tendsto_pow_resolvent_killedSemigroupOp (K : ℕ+) {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (R.piMeasure K)) :
    Tendsto (fun m : ℕ ↦ ((R.resolventApprox K t m) ^ (m + 1)) f)
      atTop (𝓝 (R.killedSemigroupOp K t f)) := by
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := (R.psiBasis K).repr f
  have hT_coord : ∀ (m : ℕ) (w : Lp ℂ 2 (R.piMeasure K)) (j : ℕ),
      ((R.psiBasis K).repr (R.resolventApprox K t m w)) j =
        (((1 + t * R.rhoSeq K j / (m + 1 : ℝ))⁻¹ : ℝ) : ℂ) * ((R.psiBasis K).repr w) j :=
    fun m w j ↦ by
    have hα : 0 < (m + 1 : ℝ) / t := div_pos (by positivity) ht
    dsimp only [resolventApprox]
    rw [smul_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      R.psiBasis_repr_resolvent_opLK K hα w j, ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 2; have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
    have hden_ne : (m + 1 : ℝ) / t + R.rhoSeq K j ≠ 0 := (add_pos hα (R.rhoSeq_pos K j)).ne'
    have h1den : 1 + t * R.rhoSeq K j / (m + 1 : ℝ) ≠ 0 :=
      (add_pos zero_lt_one (div_pos (mul_pos ht (R.rhoSeq_pos K j)) (by positivity))).ne'
    rw [← div_eq_mul_inv]; field_simp [ht.ne', hm_ne, hden_ne, h1den]
  have hpow_coord : ∀ (k m j : ℕ),
      ((R.psiBasis K).repr (((R.resolventApprox K t m) ^ k) f)) j =
        (((1 + t * R.rhoSeq K j / (m + 1 : ℝ)) ^ k : ℝ) : ℂ)⁻¹ * x j := fun k m j ↦ by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hT_coord, ih, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← mul_inv, ← pow_succ']
  let c : ℕ → ℕ → ℝ := fun m j ↦
    ((1 + t * R.rhoSeq K j / (m + 1 : ℝ)) ^ (m + 1))⁻¹ - Real.exp (-t * R.rhoSeq K j)
  have hc_bound : ∀ m j : ℕ, |c m j| ≤ 2 := fun m j ↦ by
    have hterm_nn : 0 ≤ t * R.rhoSeq K j / (m + 1 : ℝ) :=
      div_nonneg (mul_nonneg ht.le (R.rhoSeq_pos K j).le) (by positivity)
    have h1 : ((1 + t * R.rhoSeq K j / (m + 1 : ℝ)) ^ (m + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h2 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (R.rhoSeq_pos K j).le)
    have h1_nn : 0 ≤ ((1 + t * R.rhoSeq K j / (m + 1 : ℝ)) ^ (m + 1))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (by linarith) _)
    have h2_nn := (Real.exp_pos (-t * R.rhoSeq K j)).le
    dsimp only [c]; rw [abs_le]; constructor <;> linarith
  have hc_tend : ∀ j : ℕ, Tendsto (fun m : ℕ ↦ c m j) atTop (𝓝 0) := fun j ↦ by
    have hlim2 : Tendsto (fun m : ℕ ↦ (1 + t * R.rhoSeq K j / (m + 1 : ℝ)) ^ (m + 1))
        atTop (𝓝 (Real.exp (t * R.rhoSeq K j))) :=
      ((Real.tendsto_one_add_div_pow_exp (t * R.rhoSeq K j)).comp
        (tendsto_add_atTop_nat 1)).congr (fun m ↦ by simp [Function.comp_apply])
    have hinv : Tendsto (fun m : ℕ ↦ ((1 + t * R.rhoSeq K j / (m + 1 : ℝ)) ^ (m + 1))⁻¹)
        atTop (𝓝 (Real.exp (-t * R.rhoSeq K j))) := by
      have h := hlim2.inv₀ (Real.exp_pos _).ne'; rwa [← Real.exp_neg, ← neg_mul] at h
    simpa only [c, sub_self] using hinv.sub_const (Real.exp (-t * R.rhoSeq K j))
  rw [Metric.tendsto_nhds]; intro ε hε
  have hsum : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable.congr
      (fun j ↦ by simp [ENNReal.toReal_ofNat])
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_tsum_nat_add_zero hsum)) (ε ^ 2 / 8) (by positivity)
  have hfin_tend : ∀ M : ℕ, Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range M, c m j ^ 2 * ‖x j‖ ^ 2)
      atTop (𝓝 0) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      simp only [Finset.sum_range_succ]; simpa using ih.add (((hc_tend M).pow 2).mul_const _)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hfin_tend N)) (ε ^ 2 / 2) (by positivity)
  refine Eventually.mp (eventually_ge_atTop M₀) (Eventually.of_forall fun m hm ↦ ?_)
  rw [dist_eq_norm]
  let diagC : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨fun j : ℕ ↦ (c m j : ℂ), memℓp_infty ⟨2, by
    rintro _ ⟨j, rfl⟩; dsimp only; rw [Complex.norm_real, Real.norm_eq_abs]; exact hc_bound m j⟩⟩
  have hrepr : (R.psiBasis K).repr (((R.resolventApprox K t m) ^ (m + 1)) f -
      R.killedSemigroupOp K t f) = lp.diagonalCLM diagC x := by
    ext j; rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hpow_coord (m + 1) m j, lp.diagonalCLM_apply,
      R.repr_killedSemigroupOp K ht.le f j]; dsimp only [diagC, c, x]; push_cast; ring
  have hnorm_sq : ‖((R.resolventApprox K t m) ^ (m + 1)) f - R.killedSemigroupOp K t f‖ ^ 2 =
      ∑' j : ℕ, c m j ^ 2 * ‖x j‖ ^ 2 := by
    rw [← (R.psiBasis K).repr.norm_map, hrepr]
    have h :=
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (lp.diagonalCLM diagC x)).tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; rw [← h]
    exact tsum_congr fun j ↦ by
      simp only [lp.diagonalCLM_apply, diagC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
  have hcb : ∀ j : ℕ, c m j ^ 2 ≤ 4 := fun j ↦ by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hc_bound m j) 2).trans_eq (by norm_num)
  have hsum_c : Summable (fun j : ℕ ↦ c m j ^ 2 * ‖x j‖ ^ 2) :=
    (hsum.mul_left 4).of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      fun j ↦ mul_le_mul_of_nonneg_right (hcb j) (sq_nonneg _)
  have hhead := hM₀ m hm
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hhead
  have htail := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at htail
  have htail_le : (∑' j : ℕ, c m (j + N) ^ 2 * ‖x (j + N)‖ ^ 2) ≤
      4 * ∑' j : ℕ, ‖x (j + N)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact ((summable_nat_add_iff N).mpr hsum_c).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_right (hcb (j + N)) (sq_nonneg _))
      (((summable_nat_add_iff N).mpr hsum).mul_left 4)
  have hlt_sq : ‖((R.resolventApprox K t m) ^ (m + 1)) f -
      R.killedSemigroupOp K t f‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq, ← hsum_c.sum_add_tsum_nat_add N]; linarith
  nlinarith [norm_nonneg (((R.resolventApprox K t m) ^ (m + 1)) f - R.killedSemigroupOp K t f)]

private lemma tendsto_toFunPi_pow_resolvent (K : ℕ+) {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    Tendsto (fun m : ℕ ↦ R.toFunPi K (((R.resolventApprox K t m) ^ (m + 1)) f) n)
      atTop (𝓝 (R.toFunPi K (R.killedSemigroupOp K t f) n)) := by
  let ev : Lp ℂ 2 (R.piMeasure K) →L[ℂ] ℂ :=
    (((Real.sqrt (R.piWeight K n))⁻¹ : ℂ) • lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n).comp
      (R.piSqrtEquiv K).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hev_eq : ∀ w : Lp ℂ 2 (R.piMeasure K), ev w = R.toFunPi K w n :=
    fun w ↦ by simp [ev, R.toFunPi_def]
  have h := (ev.continuous.tendsto _).comp (R.tendsto_pow_resolvent_killedSemigroupOp K ht f)
  rw [hev_eq] at h; exact h.congr fun m ↦ hev_eq _

private lemma resolventApprox_nonneg (K : ℕ+) {t : ℝ} (ht : 0 < t) (m : ℕ)
    {w : Lp ℂ 2 (R.piMeasure K)} (hw_im : ∀ n : ℕ+, (R.toFunPi K w n).im = 0)
    (hw_re : ∀ n : ℕ+, 0 ≤ (R.toFunPi K w n).re) :
    (∀ n : ℕ+, (R.toFunPi K (R.resolventApprox K t m w) n).im = 0) ∧
      (∀ n : ℕ+, 0 ≤ (R.toFunPi K (R.resolventApprox K t m w) n).re) := by
  have hα : 0 < (m + 1 : ℝ) / t := div_pos (by positivity) ht
  obtain ⟨him, hre⟩ := R.resolvent_opLK_nonneg K hα hw_im hw_re
  exact ⟨fun n ↦ by dsimp only [resolventApprox]; rw [smul_apply, R.toFunPi_smul,
      Complex.im_ofReal_mul, him n, mul_zero],
    fun n ↦ by dsimp only [resolventApprox]; rw [smul_apply, R.toFunPi_smul,
      Complex.re_ofReal_mul]; exact mul_nonneg hα.le (hre n)⟩

private lemma pow_resolventApprox_nonneg (K : ℕ+) {t : ℝ} (ht : 0 < t) (k m : ℕ)
    {w : Lp ℂ 2 (R.piMeasure K)} (hw_im : ∀ n : ℕ+, (R.toFunPi K w n).im = 0)
    (hw_re : ∀ n : ℕ+, 0 ≤ (R.toFunPi K w n).re) :
    (∀ n : ℕ+, (R.toFunPi K (((R.resolventApprox K t m) ^ k) w) n).im = 0) ∧
      (∀ n : ℕ+, 0 ≤ (R.toFunPi K (((R.resolventApprox K t m) ^ k) w) n).re) := by
  induction k with
  | zero => exact ⟨hw_im, hw_re⟩
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact R.resolventApprox_nonneg K ht m ih.1 ih.2

/-- **Positivity preservation of $S_t^{(K)}$**: if $f(n) \in [0, \infty)$ for all $n$, then
$(S_t^{(K)} f)(n) \in [0, \infty)$ for all $n$ and $t \ge 0$. -/
theorem killedSemigroupOp_nonneg (K : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    {f : Lp ℂ 2 (R.piMeasure K)} (hf_im : ∀ n : ℕ+, (R.toFunPi K f n).im = 0)
    (hf_re : ∀ n : ℕ+, 0 ≤ (R.toFunPi K f n).re) :
    (∀ n : ℕ+, (R.toFunPi K (R.killedSemigroupOp K t f) n).im = 0) ∧
      (∀ n : ℕ+, 0 ≤ (R.toFunPi K (R.killedSemigroupOp K t f) n).re) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hf_im, hf_re]
  · refine ⟨fun n ↦ tendsto_nhds_unique
      ((Complex.continuous_im.continuousAt.tendsto.comp
        (R.tendsto_toFunPi_pow_resolvent K ht_pos f n)).congr fun m ↦
          (R.pow_resolventApprox_nonneg K ht_pos (m + 1) m hf_im hf_re).1 n) tendsto_const_nhds,
      fun n ↦ ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
        (R.tendsto_toFunPi_pow_resolvent K ht_pos f n)) (Eventually.of_forall fun m ↦
          (R.pow_resolventApprox_nonneg K ht_pos (m + 1) m hf_im hf_re).2 n)⟩

/-- **Sub-Markovianity of $S_t^{(K)}$**: $(S_t^{(K)} \mathbf{1})(n) \le 1$ for all $t \ge 0$ and
$n \in \mathbb{Z}_{>0}$. -/
theorem killedSemigroupOp_constOnePi_le (K : ℕ+) {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) :
    (R.toFunPi K (R.killedSemigroupOp K t (R.constOnePi K)) n).re ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hpow : ∀ k m : ℕ,
        ∀ j : ℕ+, (R.toFunPi K (((R.resolventApprox K t m) ^ k) (R.constOnePi K)) j).re ≤ 1 :=
      fun k m ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro j; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        have hnn := R.pow_resolventApprox_nonneg K ht_pos k m
          (fun _ ↦ by rw [R.toFunPi_constOnePi]; simp) (fun _ ↦ by rw [R.toFunPi_constOnePi]; simp)
        have hsub : R.constOnePi K - ((R.resolventApprox K t m) ^ k) (R.constOnePi K) =
            R.constOnePi K + (-1 : ℂ) • ((R.resolventApprox K t m) ^ k) (R.constOnePi K) := by
          rw [sub_eq_add_neg, neg_one_smul]
        have h1 := (R.resolventApprox_nonneg K ht_pos m
          (w := R.constOnePi K - ((R.resolventApprox K t m) ^ k) (R.constOnePi K))
          (fun i ↦ by rw [hsub, R.toFunPi_add, R.toFunPi_smul]; simp [hnn.1 i])
          (fun i ↦ by rw [hsub, R.toFunPi_add, R.toFunPi_smul]; simp [ih i])).2 j
        rw [map_sub, sub_eq_add_neg, ← neg_one_smul ℂ, R.toFunPi_add, R.toFunPi_smul] at h1
        simp only [Complex.add_re, Complex.neg_re, neg_mul, one_mul] at h1
        have hle1 : (R.toFunPi K (R.resolventApprox K t m (R.constOnePi K)) j).re ≤ 1 := by
          dsimp only [resolventApprox]; rw [smul_apply]
          exact R.smul_resolvent_opLK_constOnePi_le K (div_pos (by positivity) ht_pos) j
        linarith
    exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
      (R.tendsto_toFunPi_pow_resolvent K ht_pos (R.constOnePi K) n))
      (Eventually.of_forall fun m ↦ hpow (m + 1) m n)

/-- **Conditional Jensen inequality for $S_t^{(K)}$** (Section 1.3, line 320): for any bounded
$f \in L^2(\pi^{(K)})$ and $f_{\mathrm{sq}}(n) = |f(n)|^2$, we have
$|(S_t^{(K)} f)(n)|^2 \le (S_t^{(K)} f_{\mathrm{sq}})(n)$ for all $t \ge 0$ and
$n \in \mathbb{Z}_{>0}$. -/
theorem killedSemigroupOp_jensen (K : ℕ+) {t : ℝ} (ht : 0 ≤ t)
    (f fSq : Lp ℂ 2 (R.piMeasure K))
    (hfSq : ∀ n : ℕ+, R.toFunPi K fSq n = (‖R.toFunPi K f n‖ ^ 2 : ℂ)) (n : ℕ+) :
    ‖R.toFunPi K (R.killedSemigroupOp K t f) n‖ ^ 2 ≤
      (R.toFunPi K (R.killedSemigroupOp K t fSq) n).re := by
  let w : ℂ := R.toFunPi K (R.killedSemigroupOp K t f) n
  by_cases hw : w = 0
  · dsimp only [w] at hw; rw [hw, norm_zero, zero_pow two_ne_zero]
    exact (R.killedSemigroupOp_nonneg K ht
      (fun m ↦ by rw [hfSq m, ← Complex.ofReal_pow, Complex.ofReal_im])
      (fun m ↦ by rw [hfSq m, ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _)).2 n
  · let c : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]; rw [norm_div, starRingEnd_apply, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]
    have hc_mul : (c * w).re = ‖w‖ := by
      dsimp only [c]; rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), Complex.ofReal_re]
    let rePart : Lp ℂ 2 (R.piMeasure K) → Lp ℂ 2 (R.piMeasure K) := fun g ↦
      R.piSqrtEquiv K (lpRePart ((R.piSqrtEquiv K).symm g))
    have hrePart_toFun : ∀ (g : Lp ℂ 2 (R.piMeasure K)) (m : ℕ+),
        R.toFunPi K (rePart g) m = ((R.toFunPi K g m).re : ℂ) := fun g m ↦ by
      dsimp only [rePart]; rw [R.toFunPi_piSqrtEquiv]
      change (((Real.sqrt (R.piWeight K m))⁻¹ : ℂ) *
        ((((R.piSqrtEquiv K).symm g m).re : ℝ) : ℂ)) = _
      rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, Complex.re_ofReal_mul, Complex.ofReal_mul,
        ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (R.piWeight_pos K m)).ne'),
        one_mul]
    have hSt_comm : ∀ g : Lp ℂ 2 (R.piMeasure K),
        R.killedSemigroupOp K t (rePart g) = rePart (R.killedSemigroupOp K t g) := fun g ↦ by
      have hcomm : ∀ u : Lp ℂ 2 (R.piMeasure K),
          (R.psiBasis K).repr (rePart u) = lpRePart ((R.psiBasis K).repr u) := fun u ↦ by
        ext j; change ((R.psiBasis K).repr (rePart u)) j = (((R.psiBasis K).repr u) j).re
        rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, R.psiBasis_apply,
          R.inner_piMeasure_eq_tsum K, R.inner_piMeasure_eq_tsum K, Complex.re_tsum
            (R.summable_piWeight_mul_conj_mul K (R.psiVec K j) u), Complex.ofReal_tsum]
        refine tsum_congr fun k ↦ ?_
        have hconj : starRingEnd ℂ (R.toFunPi K (R.psiVec K j) k) =
            ((R.toFunPi K (R.psiVec K j) k).re : ℂ) :=
          Complex.ext (by simp) (by simp [R.toFunPi_psiVec_im_eq_zero K j k])
        rw [hrePart_toFun, hconj, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← Complex.ofReal_mul]
      apply (R.psiBasis K).repr.injective; ext j
      rw [R.repr_killedSemigroupOp K ht (rePart g) j, hcomm g, hcomm (R.killedSemigroupOp K t g)]
      change (Real.exp (-t * R.rhoSeq K j) : ℂ) * (((R.psiBasis K).repr g) j).re =
        (((R.psiBasis K).repr (R.killedSemigroupOp K t g)) j).re
      rw [R.repr_killedSemigroupOp K ht g j, Complex.re_ofReal_mul, Complex.ofReal_mul]
    let lam : ℝ := ‖w‖
    let v : Lp ℂ 2 (R.piMeasure K) :=
      fSq + ((-(2 * lam) : ℝ) : ℂ) • rePart (c • f) + ((lam ^ 2 : ℝ) : ℂ) • R.constOnePi K
    have hSv_nn := (R.killedSemigroupOp_nonneg K ht (f := v)
      (fun m ↦ by dsimp only [v]; rw [R.toFunPi_add, R.toFunPi_add, R.toFunPi_smul, R.toFunPi_smul,
        hfSq m, hrePart_toFun, R.toFunPi_constOnePi]; simp [← Complex.ofReal_pow])
      (fun m ↦ by
        dsimp only [v]; rw [R.toFunPi_add, R.toFunPi_add, R.toFunPi_smul, R.toFunPi_smul, hfSq m,
          hrePart_toFun, R.toFunPi_constOnePi, R.toFunPi_smul, ← Complex.ofReal_pow]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, mul_one]
        have hcs : (c * R.toFunPi K f m).re ≤ ‖R.toFunPi K f m‖ := (le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hc_norm, one_mul]))
        have hlam_nn : 0 ≤ lam := norm_nonneg w
        nlinarith [sq_nonneg (‖R.toFunPi K f m‖ - lam)])).2 n
    dsimp only [v] at hSv_nn
    rw [map_add, map_add, map_smul, map_smul, R.toFunPi_add, R.toFunPi_add, R.toFunPi_smul,
      R.toFunPi_smul, hSt_comm, hrePart_toFun, map_smul, R.toFunPi_smul] at hSv_nn
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hSv_nn
    have hcw : (c * R.toFunPi K (R.killedSemigroupOp K t f) n).re = lam := hc_mul
    rw [hcw] at hSv_nn; have hS1 := R.killedSemigroupOp_constOnePi_le K ht n
    dsimp only [lam, w] at hSv_nn ⊢
    nlinarith [sq_nonneg ‖R.toFunPi K (R.killedSemigroupOp K t f) n‖]

end KilledSemigroupProperties

/-! ### 2. Weighted $L^2$ Equivalences and $C_0$-Contraction Semigroup on $L^2(\nu^{(K)})$ -/

section ContractionAndRelaxation

private lemma qsdMeasure_eq_dwm (K : ℕ+) :
    R.qsdMeasure K = discreteWeightMeasure (R.qsdWeight K) := by
  rw [R.qsdMeasure_def K, discreteWeightMeasure_def]

private lemma toFunPi_toLp (K : ℕ+) {g : ℕ+ → ℂ} (hg : MemLp g 2 (R.piMeasure K)) (n : ℕ+) :
    R.toFunPi K (hg.toLp g) n = g n := by
  rw [R.toFunPi_eq_coeFn]; have hae := hg.coeFn_toLp
  rw [R.ae_piMeasure_iff_forall K] at hae; exact hae n

/-- Norm squared identity $\|f\|_{L^2(\pi^{(K)})}^2 = \sum_{n \ge 1} \pi_n^{(K)} |f(n)|^2$. -/
lemma norm_sq_piMeasure_eq_tsum (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) :
    Summable (fun n : ℕ+ ↦ R.piWeight K n * ‖R.toFunPi K f n‖ ^ 2) ∧
      ‖f‖ ^ 2 = ∑' n : ℕ+, R.piWeight K n * ‖R.toFunPi K f n‖ ^ 2 := by
  have hpt : ∀ n : ℕ+, ‖((R.piSqrtEquiv K).symm f) n‖ ^ 2 =
      R.piWeight K n * ‖R.toFunPi K f n‖ ^ 2 := fun n ↦ by
    rw [R.piSqrtEquiv_symm_apply_eq_toFunPi, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (R.piWeight_pos K n).le]
  have hsum := (memℓp_two_iff_summable_norm_sqK.mp
    (lp.memℓp ((R.piSqrtEquiv K).symm f))).congr hpt
  have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((R.piSqrtEquiv K).symm f)).tsum_eq
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact ⟨hsum, by rw [← (R.piSqrtEquiv K).symm.norm_map, ← h]; exact tsum_congr hpt⟩

private lemma lp_norm_sq_of_eq_dwm {μ : Measure ℕ+} {w : ℕ+ → ℝ} (hw : ∀ n : ℕ+, 0 < w n)
    (hμ : μ = discreteWeightMeasure w) (g : Lp ℂ 2 μ) :
    Summable (fun n : ℕ+ ↦ w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2) ∧
      ‖g‖ ^ 2 = ∑' n : ℕ+, w n * ‖(g : ℕ+ → ℂ) n‖ ^ 2 := by
  subst hμ; exact lp_norm_sq_discreteWeightMeasure hw g

/-- Continuous linear equivalence between $L^2(\sum_n w(n) \delta_n)$ and $L^2(\pi^{(K)})$ given by
pointwise multiplication by a positive weight $\alpha$ satisfying two-sided uniform comparability
with $\pi^{(K)}$. -/
def weightedMeasureEquivPi (K : ℕ+) (w α : ℕ+ → ℝ)
    (hw : ∀ n : ℕ+, 0 < w n) (hα : ∀ n : ℕ+, 0 < α n)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hb₁ : ∀ n : ℕ+, R.piWeight K n * α n ^ 2 ≤ C₁ * w n)
    (hb₂ : ∀ n : ℕ+, w n ≤ C₂ * (R.piWeight K n * α n ^ 2)) :
    Lp ℂ 2 (discreteWeightMeasure w) ≃L[ℂ] Lp ℂ 2 (R.piMeasure K) := by
  have hpt_to : ∀ (g : ℕ+ → ℂ) (n : ℕ+),
      R.piWeight K n * ‖(α n : ℂ) * g n‖ ^ 2 ≤ C₁ * (w n * ‖g n‖ ^ 2) := fun g n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα n).le, mul_pow, ← mul_assoc,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb₁ n) (sq_nonneg _)
  have hpt_inv : ∀ (f : ℕ+ → ℂ) (n : ℕ+),
      w n * ‖((α n : ℝ) : ℂ)⁻¹ * f n‖ ^ 2 ≤ C₂ * (R.piWeight K n * ‖f n‖ ^ 2) := fun f n ↦ by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hα n).le, mul_pow, inv_pow]
    have hα_ne : α n ≠ 0 := (hα n).ne'
    calc w n * ((α n ^ 2)⁻¹ * ‖f n‖ ^ 2)
        ≤ (C₂ * (R.piWeight K n * α n ^ 2)) * ((α n ^ 2)⁻¹ * ‖f n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hb₂ n) (by positivity)
      _ = C₂ * (R.piWeight K n * ‖f n‖ ^ 2) := by field_simp [hα_ne]
  have hmem_to : ∀ g : Lp ℂ 2 (discreteWeightMeasure w),
      MemLp (fun n : ℕ+ ↦ (α n : ℂ) * (g : ℕ+ → ℂ) n) 2 (R.piMeasure K) := fun g ↦ by
    rw [R.piMeasure_eq_dwm K]
    exact memLp_two_discreteWeightMeasure_of_summable (R.piWeight_pos K)
      (((lp_norm_sq_discreteWeightMeasure hw g).1.mul_left C₁).of_nonneg_of_le
        (fun n ↦ mul_nonneg (R.piWeight_pos K n).le (sq_nonneg _)) (hpt_to _))
  have hmem_inv : ∀ f : Lp ℂ 2 (R.piMeasure K),
      MemLp (fun n : ℕ+ ↦ ((α n : ℝ) : ℂ)⁻¹ * R.toFunPi K f n) 2 (discreteWeightMeasure w) :=
    fun f ↦ memLp_two_discreteWeightMeasure_of_summable hw
      ((((R.norm_sq_piMeasure_eq_tsum K f).1).mul_left C₂).of_nonneg_of_le
        (fun n ↦ mul_nonneg (hw n).le (sq_nonneg _)) (hpt_inv _))
  let toLin : Lp ℂ 2 (discreteWeightMeasure w) →ₗ[ℂ] Lp ℂ 2 (R.piMeasure K) :=
    { toFun := fun g ↦ (hmem_to g).toLp _
      map_add' := fun g₁ g₂ ↦ R.toFunPi_ext K fun n ↦ by
        have haeg := Lp.coeFn_add g₁ g₂; rw [ae_discreteWeightMeasure_iff hw] at haeg
        simp only [R.toFunPi_add, R.toFunPi_toLp, haeg n, Pi.add_apply]; ring
      map_smul' := fun a g ↦ R.toFunPi_ext K fun n ↦ by
        have haeg := Lp.coeFn_smul a g; rw [ae_discreteWeightMeasure_iff hw] at haeg
        simp only [RingHom.id_apply, R.toFunPi_smul, R.toFunPi_toLp, haeg n, Pi.smul_apply,
          smul_eq_mul]; ring }
  let invLin : Lp ℂ 2 (R.piMeasure K) →ₗ[ℂ] Lp ℂ 2 (discreteWeightMeasure w) :=
    { toFun := fun f ↦ (hmem_inv f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext; rw [ae_discreteWeightMeasure_iff hw]; intro n
        have hae := Lp.coeFn_add ((hmem_inv f₁).toLp _) ((hmem_inv f₂).toLp _)
        rw [ae_discreteWeightMeasure_iff hw] at hae
        rw [hae n, Pi.add_apply, toLp_discreteWeightMeasure_apply hw,
          toLp_discreteWeightMeasure_apply hw, toLp_discreteWeightMeasure_apply hw,
          R.toFunPi_add]; ring
      map_smul' := fun a f ↦ by
        apply Lp.ext; rw [ae_discreteWeightMeasure_iff hw]; intro n
        have hae := Lp.coeFn_smul a ((hmem_inv f).toLp _)
        rw [ae_discreteWeightMeasure_iff hw] at hae; simp only [RingHom.id_apply]
        rw [hae n, Pi.smul_apply, smul_eq_mul, toLp_discreteWeightMeasure_apply hw,
          toLp_discreteWeightMeasure_apply hw, R.toFunPi_smul]; ring }
  refine
    { toLinearEquiv :=
        { toLinearMap := toLin, invFun := invLin
          left_inv := fun g ↦ by
            apply Lp.ext; rw [ae_discreteWeightMeasure_iff hw]; intro n
            change ((hmem_inv ((hmem_to g).toLp _)).toLp _ : ℕ+ → ℂ) n = (g : ℕ+ → ℂ) n
            rw [toLp_discreteWeightMeasure_apply hw, R.toFunPi_toLp,
              inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hα n).ne')]
          right_inv := fun f ↦ R.toFunPi_ext K fun n ↦ by
            change R.toFunPi K ((hmem_to ((hmem_inv f).toLp _)).toLp _) n = R.toFunPi K f n
            rw [R.toFunPi_toLp, toLp_discreteWeightMeasure_apply hw,
              mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hα n).ne')] }
      continuous_toFun := AddMonoidHomClass.continuous_of_bound toLin (Real.sqrt C₁) (fun g ↦ by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        obtain ⟨hsum_w, hnorm_w⟩ := lp_norm_sq_discreteWeightMeasure hw g
        obtain ⟨hsum_to, hnorm_to⟩ := R.norm_sq_piMeasure_eq_tsum K (toLin g)
        rw [mul_pow, Real.sq_sqrt hC₁.le, hnorm_w, hnorm_to, ← tsum_mul_left]
        refine hsum_to.tsum_le_tsum (fun n ↦ ?_) (hsum_w.mul_left C₁)
        change R.piWeight K n * ‖R.toFunPi K ((hmem_to g).toLp _) n‖ ^ 2 ≤ _
        rw [R.toFunPi_toLp K (hmem_to g) n]; exact hpt_to _ n)
      continuous_invFun := AddMonoidHomClass.continuous_of_bound invLin (Real.sqrt C₂) (fun f ↦ by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        obtain ⟨hsum_pi, hnorm_pi⟩ := R.norm_sq_piMeasure_eq_tsum K f
        obtain ⟨hsum_inv, hnorm_inv⟩ := lp_norm_sq_discreteWeightMeasure hw (invLin f)
        rw [mul_pow, Real.sq_sqrt hC₂.le, hnorm_inv, hnorm_pi, ← tsum_mul_left]
        refine hsum_inv.tsum_le_tsum (fun n ↦ ?_) (hsum_pi.mul_left C₂)
        change w n * ‖((hmem_inv f).toLp _ : ℕ+ → ℂ) n‖ ^ 2 ≤ _
        rw [toLp_discreteWeightMeasure_apply hw (hmem_inv f) n]; exact hpt_inv _ n) }

/-- Pointwise evaluation formula for `weightedMeasureEquivPi`. -/
lemma toFunPi_weightedMeasureEquivPi (K : ℕ+) (w α : ℕ+ → ℝ)
    (hw : ∀ n : ℕ+, 0 < w n) (hα : ∀ n : ℕ+, 0 < α n)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hb₁ : ∀ n : ℕ+, R.piWeight K n * α n ^ 2 ≤ C₁ * w n)
    (hb₂ : ∀ n : ℕ+, w n ≤ C₂ * (R.piWeight K n * α n ^ 2))
    (g : Lp ℂ 2 (discreteWeightMeasure w)) (n : ℕ+) :
    R.toFunPi K (R.weightedMeasureEquivPi K w α hw hα hC₁ hC₂ hb₁ hb₂ g) n =
      (α n : ℂ) * (g : ℕ+ → ℂ) n :=
  R.toFunPi_toLp K (by
    rw [R.piMeasure_eq_dwm K]
    exact memLp_two_discreteWeightMeasure_of_summable (R.piWeight_pos K)
      (((lp_norm_sq_discreteWeightMeasure hw g).1.mul_left C₁).of_nonneg_of_le
        (fun m ↦ mul_nonneg (R.piWeight_pos K m).le (sq_nonneg _)) fun m ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα m).le, mul_pow, ← mul_assoc,
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hb₁ m) (sq_nonneg _))) n

private lemma ae_qsdMeasure_iff_forall (K : ℕ+) {α : Type*} {f g : ℕ+ → α} :
    f =ᵐ[R.qsdMeasure K] g ↔ ∀ n : ℕ+, f n = g n := by
  rw [R.qsdMeasure_eq_dwm K]; exact ae_discreteWeightMeasure_iff (R.qsdWeight_pos K)

/-- Pointwise evaluation on `Lp ℂ 2 (R.qsdMeasure K)`. -/
def toFunPiQsd (K : ℕ+) (g : Lp ℂ 2 (R.qsdMeasure K)) (n : ℕ+) : ℂ := (g : ℕ+ → ℂ) n

lemma toFunPiQsd_def (K : ℕ+) (g : Lp ℂ 2 (R.qsdMeasure K)) (n : ℕ+) :
    R.toFunPiQsd K g n = (g : ℕ+ → ℂ) n := by rfl

lemma toFunPiQsd_ext (K : ℕ+) {g₁ g₂ : Lp ℂ 2 (R.qsdMeasure K)}
    (h : ∀ n : ℕ+, R.toFunPiQsd K g₁ n = R.toFunPiQsd K g₂ n) : g₁ = g₂ := by
  apply Lp.ext; rw [R.ae_qsdMeasure_iff_forall K]; exact h

@[simp, grind =]
lemma toFunPiQsd_add (K : ℕ+) (g₁ g₂ : Lp ℂ 2 (R.qsdMeasure K)) (n : ℕ+) :
    R.toFunPiQsd K (g₁ + g₂) n = R.toFunPiQsd K g₁ n + R.toFunPiQsd K g₂ n := by
  have hae := Lp.coeFn_add g₁ g₂; rw [R.ae_qsdMeasure_iff_forall K] at hae; exact hae n

@[simp, grind =]
lemma toFunPiQsd_smul (K : ℕ+) (c : ℂ) (g : Lp ℂ 2 (R.qsdMeasure K)) (n : ℕ+) :
    R.toFunPiQsd K (c • g) n = c * R.toFunPiQsd K g n := by
  have hae := Lp.coeFn_smul c g; rw [R.ae_qsdMeasure_iff_forall K] at hae; exact hae n

private lemma lp_norm_sq_qsdMeasure (K : ℕ+) (g : Lp ℂ 2 (R.qsdMeasure K)) :
    Summable (fun n : ℕ+ ↦ R.qsdWeight K n * ‖R.toFunPiQsd K g n‖ ^ 2) ∧
      ‖g‖ ^ 2 = ∑' n : ℕ+, R.qsdWeight K n * ‖R.toFunPiQsd K g n‖ ^ 2 :=
  lp_norm_sq_of_eq_dwm (R.qsdWeight_pos K) (R.qsdMeasure_eq_dwm K) g

/-- Norm squared identity $\|g\|_{L^2(\nu^{(K)})}^2 = \sum_{n \ge 1} \nu^{(K)}(\{n\}) |g(n)|^2$. -/
theorem norm_sq_qsdMeasure_eq_tsum (K : ℕ+) (g : Lp ℂ 2 (R.qsdMeasure K)) :
    ‖g‖ ^ 2 = ∑' n : ℕ+, R.qsdWeight K n * ‖R.toFunPiQsd K g n‖ ^ 2 :=
  (R.lp_norm_sq_qsdMeasure K g).2

/-- **Topological linear equivalence $L^2(\nu^{(K)}) \simeq_L L^2(\pi^{(K)})$** induced by the
identity map on sequences via the uniform bounds $D^{-1} \le \psi_0^{(K)} \le D$
(Section 1.3, line 306). -/
def qsdEquivPi (K : ℕ+) : Lp ℂ 2 (R.qsdMeasure K) ≃L[ℂ] Lp ℂ 2 (R.piMeasure K) := by
  let hbounds := R.exists_psiVec_zero_bounds K
  let D : ℝ := hbounds.choose; have hDpos : 0 < D := zero_lt_one.trans hbounds.choose_spec.1
  have hD := hbounds.choose_spec.2
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  have hc_pos : 0 < c := R.inner_psiVec_zero_constOnePi_pos K
  have hbase := R.weightedMeasureEquivPi K (R.qsdWeight K) (fun _ ↦ 1) (R.qsdWeight_pos K)
    (fun _ ↦ zero_lt_one) (mul_pos hDpos hc_pos) (div_pos hDpos hc_pos)
    (fun n ↦ by
      rw [one_pow, mul_one, R.qsdWeight_def, div_eq_mul_inv]
      have hmul : 1 ≤ D * (R.toFunPi K (R.psiVec K 0) n).re := by
        have := mul_le_mul_of_nonneg_left (hD n).1 hDpos.le; rwa [mul_inv_cancel₀ hDpos.ne'] at this
      have hc1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
      have hrew : D * c * (R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re * c⁻¹) =
          (c * c⁻¹) * R.piWeight K n * (D * (R.toFunPi K (R.psiVec K 0) n).re) := by ring
      dsimp only [c] at hrew hc1 ⊢; rw [hrew, hc1, one_mul]
      exact le_mul_of_one_le_right (R.piWeight_pos K n).le hmul)
    (fun n ↦ by
      rw [one_pow, mul_one, R.qsdWeight_def, div_eq_mul_inv, div_eq_mul_inv]
      have hrew : R.piWeight K n * (R.toFunPi K (R.psiVec K 0) n).re * c⁻¹ =
          ((R.toFunPi K (R.psiVec K 0) n).re) * (c⁻¹ * R.piWeight K n) := by ring
      have hrew2 : D * c⁻¹ * R.piWeight K n = D * (c⁻¹ * R.piWeight K n) := by ring
      dsimp only [c] at hrew hrew2 ⊢; rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_right (hD n).2
        (mul_nonneg (inv_nonneg.mpr hc_pos.le) (R.piWeight_pos K n).le))
  exact (R.qsdMeasure_eq_dwm K).symm ▸ hbase

@[simp, grind =]
theorem toFunPi_qsdEquivPi (K : ℕ+) (g : Lp ℂ 2 (R.qsdMeasure K)) (n : ℕ+) :
    R.toFunPi K (R.qsdEquivPi K g) n = R.toFunPiQsd K g n := by
  have heq : ∀ μ : Measure ℕ+, (h : R.qsdMeasure K = μ) →
      ∀ (e : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 (R.piMeasure K)),
        (∀ x : Lp ℂ 2 μ, R.toFunPi K (e x) n = (x : ℕ+ → ℂ) n) →
        R.toFunPi K ((h.symm ▸ e : Lp ℂ 2 (R.qsdMeasure K) ≃L[ℂ] Lp ℂ 2 (R.piMeasure K)) g) n =
          R.toFunPiQsd K g n := by rintro _ rfl e he; exact he g
  exact heq _ (R.qsdMeasure_eq_dwm K) _ fun x ↦ by
    rw [R.toFunPi_weightedMeasureEquivPi, Complex.ofReal_one, one_mul]

@[simp, grind =]
theorem toFunPiQsd_qsdEquivPi_symm (K : ℕ+) (f : Lp ℂ 2 (R.piMeasure K)) (n : ℕ+) :
    R.toFunPiQsd K ((R.qsdEquivPi K).symm f) n = R.toFunPi K f n := by
  have h := R.toFunPi_qsdEquivPi K ((R.qsdEquivPi K).symm f) n
  rw [(R.qsdEquivPi K).apply_symm_apply] at h; exact h.symm

private def killedQsdCLM (K : ℕ+) (t : ℝ) :
    Lp ℂ 2 (R.qsdMeasure K) →L[ℂ] Lp ℂ 2 (R.qsdMeasure K) :=
  ((R.qsdEquivPi K).symm.toContinuousLinearMap.comp (R.killedSemigroupOp K t)).comp
    (R.qsdEquivPi K).toContinuousLinearMap

private lemma killedQsdCLM_apply (K : ℕ+) (t : ℝ) (g : Lp ℂ 2 (R.qsdMeasure K)) :
    R.killedQsdCLM K t g = (R.qsdEquivPi K).symm (R.killedSemigroupOp K t (R.qsdEquivPi K g)) := rfl

private lemma toFunPiQsd_killedQsdCLM (K : ℕ+) (t : ℝ) (g : Lp ℂ 2 (R.qsdMeasure K)) (n : ℕ+) :
    R.toFunPiQsd K (R.killedQsdCLM K t g) n =
      R.toFunPi K (R.killedSemigroupOp K t (R.qsdEquivPi K g)) n := by
  rw [R.killedQsdCLM_apply, R.toFunPiQsd_qsdEquivPi_symm]

private theorem norm_killedQsdCLM_le (K : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ‖R.killedQsdCLM K t‖ ≤ Real.exp (-(R.rhoSeq K 0 * t) / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun g ↦ ?_
  let c : ℝ := (⟪R.psiVec K 0, R.constOnePi K⟫_ℂ).re
  obtain ⟨hsum_g, _⟩ := R.lp_norm_sq_qsdMeasure K g
  have htrunc_mem : ∀ N : ℕ, MemLp (fun n : ℕ+ ↦ if (n : ℕ) ≤ N then R.toFunPiQsd K g n else 0)
      2 (R.qsdMeasure K) := fun N ↦ by
    rw [R.qsdMeasure_eq_dwm K]
    exact memLp_two_discreteWeightMeasure_of_summable (R.qsdWeight_pos K)
      (hsum_g.of_nonneg_of_le (fun _ ↦ mul_nonneg (R.qsdWeight_pos K _).le (sq_nonneg _))
        fun n ↦ by
          by_cases hle : (n : ℕ) ≤ N
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, norm_zero, zero_pow two_ne_zero,
              mul_zero]
            exact mul_nonneg (R.qsdWeight_pos K n).le (sq_nonneg _))
  let trunc : ℕ → Lp ℂ 2 (R.qsdMeasure K) := fun N ↦ (htrunc_mem N).toLp _
  have htrunc_val : ∀ (N : ℕ) (n : ℕ+),
      R.toFunPiQsd K (trunc N) n = if (n : ℕ) ≤ N then R.toFunPiQsd K g n else 0 := fun N n ↦ by
    have hae := (htrunc_mem N).coeFn_toLp; rw [R.ae_qsdMeasure_iff_forall K] at hae; exact hae n
  have htrunc_step : ∀ N : ℕ,
      ‖R.killedQsdCLM K t (trunc N)‖ ≤ Real.exp (-(R.rhoSeq K 0 * t) / 2) * ‖trunc N‖ := fun N ↦ by
    let fN : Lp ℂ 2 (R.piMeasure K) := R.qsdEquivPi K (trunc N)
    have hsum_sq : Summable (fun n : ℕ+ ↦ R.piWeight K n * ‖(‖R.toFunPi K fN n‖ ^ 2 : ℂ)‖ ^ 2) :=
      summable_of_ne_finset_zero (s := (Finset.range N).image pnatOfNatK) fun n hn ↦ by
        have hgt : ¬ (n : ℕ) ≤ N := fun hle ↦ hn (Finset.mem_image.mpr
          ⟨(n : ℕ) - 1, Finset.mem_range.mpr (by have := n.pos; omega),
            PNat.eq (Nat.sub_add_cancel n.pos)⟩)
        rw [R.toFunPi_qsdEquivPi, htrunc_val]; simp [hgt]
    have hfSq_mem : MemLp (fun n : ℕ+ ↦ (‖R.toFunPi K fN n‖ ^ 2 : ℂ)) 2 (R.piMeasure K) := by
      rw [R.piMeasure_eq_dwm K]
      exact memLp_two_discreteWeightMeasure_of_summable (R.piWeight_pos K) hsum_sq
    let fSqN : Lp ℂ 2 (R.piMeasure K) := hfSq_mem.toLp _
    have hfSqN_val := R.toFunPi_toLp K hfSq_mem
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, ← Real.exp_nat_mul, R.norm_sq_qsdMeasure_eq_tsum K (R.killedQsdCLM K t (trunc N))]
    have hsum_lhs := (R.lp_norm_sq_qsdMeasure K (R.killedQsdCLM K t (trunc N))).1
    have hsum_rhs : Summable (fun n : ℕ+ ↦ R.qsdWeight K n *
        (R.toFunPi K (R.killedSemigroupOp K t fSqN) n).re) :=
      ((Complex.reCLM.summable (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0)
        (R.killedSemigroupOp K t fSqN))).div_const c).congr fun n ↦ by
          change (R.piWeight K n * starRingEnd ℂ (R.toFunPi K (R.psiVec K 0) n) *
            R.toFunPi K (R.killedSemigroupOp K t fSqN) n).re / c = _
          rw [R.qsdWeight_def, div_eq_mul_inv, div_eq_mul_inv, R.psiVec_zero_conj_eq_re,
            ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
    have hle_tsum := hsum_lhs.tsum_le_tsum (fun n ↦ by
      rw [R.toFunPiQsd_killedQsdCLM]; exact mul_le_mul_of_nonneg_left
        (R.killedSemigroupOp_jensen K ht fN fSqN hfSqN_val n) (R.qsdWeight_pos K n).le) hsum_rhs
    have hrhs_eq : (∑' n : ℕ+, R.qsdWeight K n *
        (R.toFunPi K (R.killedSemigroupOp K t fSqN) n).re) =
        Real.exp (-(R.rhoSeq K 0 * t)) * ‖trunc N‖ ^ 2 := by
      have hid1 : (∑' n : ℕ+, R.qsdWeight K n *
          (R.toFunPi K (R.killedSemigroupOp K t fSqN) n).re) =
          (⟪R.psiVec K 0, R.killedSemigroupOp K t fSqN⟫_ℂ).re * c⁻¹ := by
        rw [R.inner_piMeasure_eq_tsum K,
          Complex.re_tsum (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) _), ← tsum_mul_right]
        exact tsum_congr fun n ↦ by
          rw [R.qsdWeight_def, div_eq_mul_inv, R.psiVec_zero_conj_eq_re, ← Complex.ofReal_mul,
            Complex.re_ofReal_mul]; ring
      rw [hid1, ← ContinuousLinearMap.adjoint_inner_left,
        (R.killedSemigroupOp_isSelfAdjoint K t).adjoint_eq, R.killedSemigroupOp_psiVec K ht 0,
        inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, R.inner_piMeasure_eq_tsum K,
        Complex.re_tsum (R.summable_piWeight_mul_conj_mul K (R.psiVec K 0) fSqN),
        R.norm_sq_qsdMeasure_eq_tsum K (trunc N), mul_assoc,
        show -t * R.rhoSeq K 0 = -(R.rhoSeq K 0 * t) by ring]
      congr 1; rw [← tsum_mul_right]
      exact tsum_congr fun n ↦ by
        rw [R.qsdWeight_def, div_eq_mul_inv, hfSqN_val n, R.toFunPi_qsdEquivPi,
          R.psiVec_zero_conj_eq_re, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [show (2 : ℕ) * (-(R.rhoSeq K 0 * t) / 2) = -(R.rhoSeq K 0 * t) by push_cast; ring]
    linarith
  have htrunc_tend : Tendsto trunc atTop (𝓝 g) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
      (tendsto_tsum_nat_add_zero (summable_pnat_iff_natK.mp hsum_g))) (ε ^ 2) (by positivity)
    refine Eventually.mp (eventually_ge_atTop N₀) (Eventually.of_forall fun N hN ↦ ?_)
    rw [dist_eq_norm]
    have hsq_lt : ‖trunc N - g‖ ^ 2 < ε ^ 2 := by
      have hsum_ng := summable_pnat_iff_natK.mp (R.lp_norm_sq_qsdMeasure K (trunc N - g)).1
      rw [R.norm_sq_qsdMeasure_eq_tsum K (trunc N - g), tsum_pnat_eq_tsum_natK,
        ← hsum_ng.sum_add_tsum_nat_add N, Finset.sum_eq_zero (fun j hj ↦ by
          have hle : ((pnatOfNatK j : ℕ+) : ℕ) ≤ N := by
            rw [Finset.mem_range] at hj; change j + 1 ≤ N; omega
          rw [sub_eq_add_neg, ← neg_one_smul ℂ, R.toFunPiQsd_add, R.toFunPiQsd_smul,
            htrunc_val N (pnatOfNatK j), ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn)]; simp),
        zero_add]
      have htail_eq : (∑' j : ℕ, R.qsdWeight K (pnatOfNatK (j + N)) *
            ‖R.toFunPiQsd K (trunc N - g) (pnatOfNatK (j + N))‖ ^ 2) =
          ∑' j : ℕ, R.qsdWeight K (pnatOfNatK (j + N)) *
            ‖R.toFunPiQsd K g (pnatOfNatK (j + N))‖ ^ 2 := tsum_congr fun j ↦ by
        have hgt : ¬ ((pnatOfNatK (j + N) : ℕ+) : ℕ) ≤ N := by change ¬ j + N + 1 ≤ N; omega
        rw [sub_eq_add_neg, ← neg_one_smul ℂ, R.toFunPiQsd_add, R.toFunPiQsd_smul,
          htrunc_val N (pnatOfNatK (j + N)), ite_eq_right_iff.mpr (fun hn ↦ absurd hn hgt)]; simp
      rw [htail_eq]; have hm := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦
        mul_nonneg (R.qsdWeight_pos K _).le (sq_nonneg _))] at hm
      exact hm
    nlinarith [norm_nonneg (trunc N - g)]
  exact le_of_tendsto_of_tendsto
    ((R.killedQsdCLM K t).continuous.norm.continuousAt.tendsto.comp htrunc_tend)
    ((continuous_const.mul continuous_norm).continuousAt.tendsto.comp htrunc_tend)
    (Eventually.of_forall htrunc_step)

/-- The killed birth-and-death process semigroup $(S_t^{(K)})_{t \ge 0}$ realized as a strongly
continuous contraction semigroup on $L^2(\nu^{(K)}; \mathbb{C})$ (Section 1.3, lines 309–326). -/
def killedSemigroupQsd (K : ℕ+) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℂ 2 (R.qsdMeasure K)) where
  toFun t := (R.killedQsdCLM K (t : ℝ)).restrictScalars ℝ
  map_zero' := ContinuousLinearMap.ext fun g ↦ by
    change R.killedQsdCLM K 0 g = g
    rw [R.killedQsdCLM_apply, R.killedSemigroupOp_zero, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  map_add' s t := ContinuousLinearMap.ext fun g ↦ by
    change R.killedQsdCLM K ((s + t : ℝ≥0) : ℝ) g =
      R.killedQsdCLM K (s : ℝ) (R.killedQsdCLM K (t : ℝ) g)
    push_cast
    rw [R.killedQsdCLM_apply, R.killedQsdCLM_apply, R.killedQsdCLM_apply,
      R.killedSemigroupOp_add K s.coe_nonneg t.coe_nonneg, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  continuousAt_zero' g := by
    change Tendsto (fun t : ℝ≥0 ↦ R.killedQsdCLM K (t : ℝ) g) (𝓝 0) (𝓝 ((R.killedQsdCLM K 0) g))
    have h0 : R.killedQsdCLM K (0 : ℝ) g = g := by
      rw [R.killedQsdCLM_apply, R.killedSemigroupOp_zero, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [h0]
    have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 (0 : ℝ≥0)) (𝓝 (0 : ℝ)) := by
      simpa only [NNReal.coe_zero] using NNReal.continuous_coe.tendsto (0 : ℝ≥0)
    have ht0 := ((R.qsdEquivPi K).symm.continuous.continuousAt.tendsto.comp
      ((R.tendsto_killedSemigroupOp_zero K (R.qsdEquivPi K g)).comp hcoe))
    rwa [ContinuousLinearEquiv.symm_apply_apply] at ht0
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (R.norm_killedQsdCLM_le K t.coe_nonneg).trans (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (R.rhoSeq_pos K 0).le
        t.coe_nonneg)) (by norm_num)))

/-- **Exponential $L^2(\nu^{(K)})$ contraction bound** (`\label{QSD}`, line 325):
$\|S_t^{(K)}\|_{L^2(\nu^{(K)})} \le e^{-\rho_0^{(K)} t / 2}$ for all $t \ge 0$. -/
theorem norm_killedSemigroupQsd_le (K : ℕ+) (t : ℝ≥0) :
    ‖R.killedSemigroupQsd K t‖ ≤ Real.exp (-(R.rhoSeq K 0 * (t : ℝ)) / 2) := by
  change ‖(R.killedQsdCLM K (t : ℝ)).restrictScalars ℝ‖ ≤ _
  rw [ContinuousLinearMap.norm_restrictScalars]; exact R.norm_killedQsdCLM_le K t.coe_nonneg

/-- Explicit evaluation formula for `killedSemigroupQsd` via `qsdEquivPi` and
`killedSemigroupOp`. -/
theorem killedSemigroupQsd_apply (K : ℕ+) (t : ℝ≥0) (g : Lp ℂ 2 (R.qsdMeasure K)) :
    R.killedSemigroupQsd K t g =
      (R.qsdEquivPi K).symm (R.killedSemigroupOp K (t : ℝ) (R.qsdEquivPi K g)) := by
  change R.killedQsdCLM K (t : ℝ) g = _; exact R.killedQsdCLM_apply K (t : ℝ) g

end ContractionAndRelaxation

end BirthDeathRates

end Papers.arxiv_2204_10748

end
