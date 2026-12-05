module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v1),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.AsymptoticEsr

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-$K$ High-SNR OTS ESR Closed Forms and General-$N$ Offset Comparisons

This module completes Section VII-C (`BACKHAUL_BW.tex:1034-1092`) of `arXiv:2212.13931v1`:

- Case-1 counterexamples to the literal printed general-$K$ high-SNR OTS ESR expressions in Eqs.
  `\label{ERG_OTS_without_high}` and `\label{erg_asym_ots_with}`, together with the sharp repaired
  closed-form ESR theorems `esr_highSnrOtsBku_eq` and `esr_highSnrOtsBka_eq` for all $N, K \ge 1$.
- General $N \ge 1$ strict power-offset comparison theorems at $K = 1$ showing that `OTS` achieves
  strictly smaller high-SNR power offset $L^\infty$ than both `MIN-ES` and `TTS` in both the BKU
  and BKA cases (`BACKHAUL_BW.tex:1091`), plus an unconditional non-degenerate joint witness.

All results are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### Private Helpers for High-SNR Rational Kernel Integration and Measurability -/

private lemma single_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {i : ι} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  classical
  have h1 : ∀ t : Finset ι, (∀ j ∈ t, 1 ≤ f j) → 1 ≤ ∏ j ∈ t, f j := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (ht a (Finset.mem_insert_self a u))
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  rw [← Finset.mul_prod_erase s f hi]
  exact le_mul_of_one_le_right (by linarith [hf i hi])
    (h1 _ fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))

private lemma integrableOn_finset_sum_set {ι : Type*} (M : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ m ∈ M, IntegrableOn (f m) S) :
    IntegrableOn (fun x : ℝ ↦ ∑ m ∈ M, f m x) S := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun x : ℝ ↦ ∑ m ∈ insert a s, f m x) = f a + fun x : ℝ ↦ ∑ m ∈ s, f m x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_set {ι : Type*} (M : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ m ∈ M, IntegrableOn (f m) S) :
    ∫ x in S, ∑ m ∈ M, f m x = ∑ m ∈ M, ∫ x in S, f m x := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_set s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)),
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (M : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ m ∈ M, Tendsto (f m) l (𝓝 (b m))) :
    Tendsto (fun x ↦ ∑ m ∈ M, f m x) l (𝓝 (∑ m ∈ M, b m)) := by
  classical
  induction M using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma multiIndexSet_fin1 (n : ℕ) : multiIndexSet 1 n = {fun _ : Fin 1 ↦ n} := by
  ext i; simp only [mem_multiIndexSet, Fin.sum_univ_one, Finset.mem_singleton]
  exact ⟨fun hi ↦ by funext k; fin_cases k; exact hi, fun hi ↦ by simp [hi]⟩

private lemma multiCoeff_fin1 (n : ℕ) : multiCoeff (fun _ : Fin 1 ↦ n) = 1 := by
  have h := multiCoeff_eq_factorial_div (K := 1) (n := n) (i := fun _ ↦ n)
    (by rw [mem_multiIndexSet]; simp)
  have hne : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Fin.prod_univ_one, div_self hne] at h
  exact_mod_cast h

private lemma otsZeroRes_add_sum_otsPoleRes_one {K : ℕ} {a : Fin K → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_inj : Function.Injective a) {i : Fin K → ℕ}
    (hi_pos : 0 < ∑ k : Fin K, i k) :
    otsZeroRes a i + ∑ k : Fin K, otsPoleRes a i k 1 = 0 := by
  have hex : ∃ k0 : Fin K, 0 < i k0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin K, i k = 0 := Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hall k)
    omega
  obtain ⟨k0, hk0⟩ := hex
  have hlhs : Tendsto (fun x : ℝ ↦ 1 / ∏ k : Fin K, (x + a k) ^ i k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ x⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x (hx : 1 < x)
    have hprod_pos : 0 < ∏ k : Fin K, (x + a k) ^ i k :=
      Finset.prod_pos fun k _ ↦ pow_pos (by linarith [ha_pos k]) _
    rw [Real.norm_of_nonneg (by positivity), one_div]
    refine inv_anti₀ (by linarith) ?_
    have hsingle : (x + a k0) ^ i k0 ≤ ∏ k : Fin K, (x + a k) ^ i k :=
      single_le_prod_of_one_le Finset.univ (fun k ↦ (x + a k) ^ i k)
        (fun k _ ↦ one_le_pow₀ (by linarith [ha_pos k])) (Finset.mem_univ k0)
    have hxpow : x ≤ (x + a k0) ^ i k0 :=
      (by linarith [ha_pos k0] : x ≤ x + a k0).trans
        (le_self_pow₀ (by linarith [ha_pos k0]) hk0.ne')
    exact hxpow.trans hsingle
  have hterm : ∀ k : Fin K, ∀ j ∈ Finset.Icc 1 (i k),
      Tendsto (fun x : ℝ ↦ otsPoleRes a i k j * (x / (x + a k) ^ j)) atTop
        (𝓝 (if j = 1 then otsPoleRes a i k 1 else 0)) := fun k j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    by_cases hj_eq : j = 1
    · subst hj_eq
      simp only [↓reduceIte, pow_one]
      have h1 : Tendsto (fun x : ℝ ↦ (1 + a k * x⁻¹)⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun x : ℝ ↦ a k * x⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul (a k)
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        rw [add_zero] at hadd
        simpa using hadd.inv₀ one_ne_zero
      have hlim := h1.const_mul (otsPoleRes a i k 1)
      rw [mul_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      have hxa : x + a k ≠ 0 := by linarith [ha_pos k]
      field_simp [hx.ne', hxa]
    · simp only [hj_eq, ↓reduceIte]
      have hj2 : 2 ≤ j := by omega
      have h0 : Tendsto (fun x : ℝ ↦ x / (x + a k) ^ j) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun x : ℝ ↦ x⁻¹) ?_ tendsto_inv_atTop_zero
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x (hx : 1 < x)
        have hxa : 0 < x + a k := by linarith [ha_pos k]
        rw [Real.norm_of_nonneg (by positivity)]
        have hpow_ge : x ^ 2 ≤ (x + a k) ^ j :=
          (pow_le_pow_right₀ hx.le hj2).trans
            (pow_le_pow_left₀ (by linarith) (by linarith [ha_pos k]) j)
        calc x / (x + a k) ^ j ≤ x / x ^ 2 :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hpow_ge
          _ = x⁻¹ := by field_simp [hx.ne']
      simpa using h0.const_mul (otsPoleRes a i k j)
  have hrhs_sum : Tendsto
      (fun x : ℝ ↦ otsZeroRes a i +
        ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k), otsPoleRes a i k j * (x / (x + a k) ^ j))
      atTop (𝓝 (otsZeroRes a i + ∑ k : Fin K, otsPoleRes a i k 1)) := by
    refine tendsto_const_nhds.add (tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_)
    have hinner := tendsto_finset_sum_real (Finset.Icc 1 (i k)) (hterm k)
    convert hinner using 2
    by_cases hik : i k = 0
    · simp [hik, otsPoleRes_apply]
    · have h1mem : 1 ∈ Finset.Icc 1 (i k) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hik⟩
      rw [Finset.sum_ite_eq' (Finset.Icc 1 (i k)) 1 (fun _ ↦ otsPoleRes a i k 1),
        ite_eq_left_iff.mpr fun h ↦ absurd h1mem h]
  have heq : (fun x : ℝ ↦ 1 / ∏ k : Fin K, (x + a k) ^ i k) =ᶠ[atTop]
      (fun x : ℝ ↦ otsZeroRes a i +
        ∑ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k), otsPoleRes a i k j * (x / (x + a k) ^ j)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    have hpf := ots_partial_fraction ha_pos ha_inj hi_pos hx
    have hmul := congrArg (fun t ↦ x * t) hpf
    have hprod_ne : ∏ k : Fin K, (x + a k) ^ i k ≠ 0 :=
      (Finset.prod_pos fun k _ ↦ pow_pos (by linarith [ha_pos k]) _).ne'
    have hl : x * (1 / (x * ∏ k : Fin K, (x + a k) ^ i k)) = 1 / ∏ k : Fin K, (x + a k) ^ i k := by
      field_simp [hx.ne', hprod_ne]
    rw [hl, mul_add, Finset.mul_sum] at hmul
    rw [hmul]
    congr 1
    · field_simp [hx.ne']
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (tendsto_nhds_unique (hlhs.congr' heq) hrhs_sum).symm

private lemma integrableOn_highSnr_ots_kernel {K : ℕ} {a : Fin K → ℝ}
    (ha_pos : ∀ k, 0 < a k) {i : Fin K → ℕ} (hi_pos : 0 < ∑ k : Fin K, i k) :
    IntegrableOn (fun x : ℝ ↦ 1 / (x * ∏ k : Fin K, (x + a k) ^ i k)) (Ioi 1) := by
  have hex : ∃ k0 : Fin K, 0 < i k0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin K, i k = 0 := Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hall k)
    omega
  obtain ⟨k0, hk0⟩ := hex
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hprod_pos : 0 < ∏ k : Fin K, (x + a k) ^ i k :=
    Finset.prod_pos fun k _ ↦ pow_pos (by linarith [ha_pos k]) _
  rw [Real.norm_of_nonneg (by positivity)]
  have hsingle : (x + a k0) ^ i k0 ≤ ∏ k : Fin K, (x + a k) ^ i k :=
    single_le_prod_of_one_le Finset.univ (fun k ↦ (x + a k) ^ i k)
      (fun k _ ↦ one_le_pow₀ (by linarith [ha_pos k])) (Finset.mem_univ k0)
  have hx_le : x ≤ ∏ k : Fin K, (x + a k) ^ i k :=
    ((by linarith [ha_pos k0] : x ≤ x + a k0).trans
      (le_self_pow₀ (by linarith [ha_pos k0]) hk0.ne')).trans hsingle
  calc 1 / (x * ∏ k : Fin K, (x + a k) ^ i k)
      ≤ 1 / (x * x) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hx_le (by linarith))
    _ = x ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) from by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast, one_div, sq]

private lemma integral_highSnr_ots_kernel {K : ℕ} {a : Fin K → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_inj : Function.Injective a) {i : Fin K → ℕ}
    (hi_pos : 0 < ∑ k : Fin K, i k) :
    ∫ x in Ioi (1 : ℝ), 1 / (x * ∏ k : Fin K, (x + a k) ^ i k) =
      ∑ k : Fin K,
        (-otsPoleRes a i k 1 * Real.log (1 + a k) +
          ∑ j ∈ Finset.Icc 2 (i k),
            otsPoleRes a i k j / (((j - 1 : ℕ) : ℝ) * (1 + a k) ^ (j - 1))) := by
  let F : ℝ → ℝ := fun x ↦ ∑ k : Fin K,
    (otsPoleRes a i k 1 * (Real.log (x + a k) - Real.log x) -
      ∑ j ∈ Finset.Icc 2 (i k),
        otsPoleRes a i k j / (((j - 1 : ℕ) : ℝ) * (x + a k) ^ (j - 1)))
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt F (1 / (x * ∏ k : Fin K, (x + a k) ^ i k)) x := by
    intro x (hx : 1 ≤ x)
    have hx_pos : 0 < x := by linarith
    have hfk : ∀ k : Fin K, HasDerivAt
        (fun t : ℝ ↦ otsPoleRes a i k 1 * (Real.log (t + a k) - Real.log t) -
          ∑ j ∈ Finset.Icc 2 (i k),
            otsPoleRes a i k j / (((j - 1 : ℕ) : ℝ) * (t + a k) ^ (j - 1)))
        (otsPoleRes a i k 1 * ((x + a k)⁻¹ - x⁻¹) +
          ∑ j ∈ Finset.Icc 2 (i k), otsPoleRes a i k j / (x + a k) ^ j) x := fun k ↦ by
      have hxa : 0 < x + a k := by linarith [ha_pos k]
      have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + a k)) (x + a k)⁻¹ x := by
        have h := (Real.hasDerivAt_log hxa.ne').comp x ((hasDerivAt_id x).add_const (a k))
        change HasDerivAt (fun t : ℝ ↦ Real.log (t + a k)) ((x + a k)⁻¹ * 1) x at h
        rwa [mul_one] at h
      have hpart1 := (hlog1.sub (Real.hasDerivAt_log hx_pos.ne')).const_mul (otsPoleRes a i k 1)
      have hpart2 : HasDerivAt
          (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 2 (i k),
            otsPoleRes a i k j / (((j - 1 : ℕ) : ℝ) * (t + a k) ^ (j - 1)))
          (∑ j ∈ Finset.Icc 2 (i k), -(otsPoleRes a i k j / (x + a k) ^ j)) x := by
        refine HasDerivAt.fun_sum fun j hj ↦ ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hm_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_d : HasDerivAt (fun t : ℝ ↦ (t + a k) ^ (j - 1))
            (((j - 1 : ℕ) : ℝ) * (x + a k) ^ (j - 2)) x := by
          have h1 := ((hasDerivAt_id x).add_const (a k)).pow (j - 1)
          change HasDerivAt (fun t : ℝ ↦ (t + a k) ^ (j - 1))
            (((j - 1 : ℕ) : ℝ) * (x + a k) ^ (j - 1 - 1) * 1) x at h1
          simpa [Nat.sub_sub] using h1
        have hden_d := hpow_d.const_mul ((j - 1 : ℕ) : ℝ)
        have hinv_d := (hden_d.inv (by positivity)).const_mul (otsPoleRes a i k j)
        have heq_fun : (fun t : ℝ ↦
            otsPoleRes a i k j / (((j - 1 : ℕ) : ℝ) * (t + a k) ^ (j - 1))) =
            fun t ↦ otsPoleRes a i k j * (((j - 1 : ℕ) : ℝ) * (t + a k) ^ (j - 1))⁻¹ := by
          ext t; rw [div_eq_mul_inv]
        rw [heq_fun]
        convert hinv_d using 1
        have hj_eq : (x + a k) ^ j = (x + a k) ^ (j - 2) * (x + a k) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hj1_eq : (x + a k) ^ (j - 1) = (x + a k) ^ (j - 2) * (x + a k) := by
          rw [← pow_succ]; congr 1; omega
        have hpow_ne : (x + a k) ^ (j - 2) ≠ 0 := by positivity
        rw [hj_eq, hj1_eq]
        field_simp [hm_pos.ne', hxa.ne', hpow_ne]
      have hsub := hpart1.sub hpart2
      convert hsub using 1
      rw [Finset.sum_neg_distrib, sub_neg_eq_add]
    have hF := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hfk k
    convert hF using 1
    rw [ots_partial_fraction ha_pos ha_inj hi_pos hx_pos]
    have hres0 := otsZeroRes_add_sum_otsPoleRes_one ha_pos ha_inj hi_pos
    have hzero : otsZeroRes a i = -∑ k : Fin K, otsPoleRes a i k 1 := by linarith
    rw [hzero, neg_div, Finset.sum_div, Finset.sum_add_distrib]
    have hsplit : ∀ k : Fin K, ∑ j ∈ Finset.Icc 1 (i k), otsPoleRes a i k j / (x + a k) ^ j =
        otsPoleRes a i k 1 / (x + a k) +
          ∑ j ∈ Finset.Icc 2 (i k), otsPoleRes a i k j / (x + a k) ^ j := fun k ↦ by
      by_cases hik : i k = 0
      · simp [hik, otsPoleRes_apply]
      · have hIcc : Finset.Icc 1 (i k) = insert 1 (Finset.Icc 2 (i k)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), pow_one]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpair : -(∑ k : Fin K, otsPoleRes a i k 1 / x) +
        ∑ k : Fin K, otsPoleRes a i k 1 / (x + a k) =
        ∑ k : Fin K, otsPoleRes a i k 1 * ((x + a k)⁻¹ - x⁻¹) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _k : Fin K, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
    have hlog : Tendsto (fun x : ℝ ↦ otsPoleRes a i k 1 * (Real.log (x + a k) - Real.log x))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log (1 + a k * x⁻¹)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun x : ℝ ↦ 1 + a k * x⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.const_mul (a k))
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
        rw [Real.log_one] at h; exact h
      have hm := h1.const_mul (otsPoleRes a i k 1)
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      have hxa : 0 < x + a k := by linarith [ha_pos k]
      have hdiv : 1 + a k * x⁻¹ = (x + a k) / x := by field_simp [hx.ne']
      rw [hdiv, Real.log_div hxa.ne' hx.ne']
    have hpole : Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 2 (i k),
        otsPoleRes a i k j / (((j - 1 : ℕ) : ℝ) * (x + a k) ^ (j - 1))) atTop (𝓝 0) := by
      have hz : (0 : ℝ) = ∑ _j ∈ Finset.Icc 2 (i k), (0 : ℝ) := by simp
      rw [hz]
      refine tendsto_finset_sum_real (Finset.Icc 2 (i k)) fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow_top : Tendsto (fun x : ℝ ↦ (x + a k) ^ (j - 1)) atTop atTop :=
        (tendsto_pow_atTop (by omega : j - 1 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds)
      have hden_top : Tendsto (fun x : ℝ ↦ ((j - 1 : ℕ) : ℝ) * (x + a k) ^ (j - 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr (by omega)) hpow_top
      simpa using tendsto_const_nhds.div_atTop hden_top
    simpa using hlog.sub hpole
  have hint := integrableOn_highSnr_ots_kernel ha_pos hi_pos
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hftc, zero_sub]
  dsimp only [F]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by simp [Real.log_one]; ring

private lemma sum_highSnr_ots_cdf_tail_div_eq {K : ℕ} {lamD x : ℝ} (hlamD : 0 < lamD)
    (n : ℕ) (lamE : Fin K → ℝ) :
    (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n / x =
      ∑ i ∈ multiIndexSet K n,
        (multiCoeff i : ℝ) * (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
          (1 / (x * ∏ k : Fin K, (x + lamE k / lamD) ^ i k)) := by
  have hterm : ∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k) =
      ∑ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) * (1 / (x + lamE k / lamD)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hden : lamD * x + lamE k = lamD * (x + lamE k / lamD) := by field_simp [hlamD.ne']
    rw [hden, div_mul_eq_div_div, div_eq_mul_inv, one_div]
  rw [hterm, sum_pow_eq_sum_multiIndexSet K n, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ k : Fin K, ((hypoDistinctPDFWeight lamE k / lamD) *
      (1 / (x + lamE k / lamD))) ^ i k =
      (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) /
        ∏ k : Fin K, (x + lamE k / lamD) ^ i k := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, one_div, inv_pow, Finset.prod_inv_distrib,
      div_eq_mul_inv]
  rw [hprod]; ring

private lemma measurable_sup'_fin_ots {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
    {f : Fin N → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x : α ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ f n x) := by
  have hsel : Measurable (fun x : α ↦ argMaxFin fun n ↦ f n x) := measurable_argMaxFin hf
  have hfun : (fun x : α ↦ Finset.univ.sup' Finset.univ_nonempty fun n ↦ f n x) =
      fun x ↦ f (argMaxFin fun n ↦ f n x) x := by
    ext x; exact (apply_argMaxFin_eq_sup' fun n ↦ f n x).symm
  rw [hfun]; intro u hu
  have hpre : (fun x : α ↦ f (argMaxFin fun n ↦ f n x) x) ⁻¹' u =
      ⋃ n : Fin N, (f n ⁻¹' u) ∩ ((fun x : α ↦ argMaxFin fun m ↦ f m x) ⁻¹' {n}) := by
    ext x; simp [eq_comm]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hf n hu).inter (hsel (measurableSet_singleton n))

private lemma aemeasurable_highSnrOtsBku_aux {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (highSnrOtsBku B SD SE) P := by
  let ratio0 : Fin N → (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n de ↦ de.1 n / de.2 n
  have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).div
      ((measurable_pi_apply n).comp measurable_snd)
  let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMaxFin fun n ↦ ratio0 n p.2
  have hsel_meas : Measurable sel := (measurable_argMaxFin hratio0_meas).comp measurable_snd
  have hb_meas : Measurable (fun p : CanonicalChannelTuple N ↦ p.1 (sel p)) := by
    intro u hu
    have hpre : (fun p : CanonicalChannelTuple N ↦ p.1 (sel p)) ⁻¹' u =
        ⋃ n : Fin N, ((fun p : CanonicalChannelTuple N ↦ p.1 n) ⁻¹' u) ∩ (sel ⁻¹' {n}) := by
      ext p; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (((measurable_pi_apply n).comp measurable_fst) hu).inter
        (hsel_meas (measurableSet_singleton n))
  have hR_meas : Measurable (highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
      (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n)) := by
    have hR_eq : highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
        (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n) = fun p ↦
        if p.1 (sel p) then Finset.univ.sup' Finset.univ_nonempty fun n ↦ ratio0 n p.2 else 1 := by
      ext p; simp only [highSnrOtsBku_apply, highSnrRatio_apply, sel, ratio0]
      rw [apply_argMaxFin_eq_sup' (fun n ↦ p.2.1 n / p.2.2 n)]
    rw [hR_eq]
    exact Measurable.ite (hb_meas (measurableSet_singleton true))
      ((measurable_sup'_fin_ots hratio0_meas).comp measurable_snd) measurable_const
  have hcomp : highSnrOtsBku B SD SE =
      (highSnrOtsBku (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
        (fun n p ↦ p.2.1 n) (fun n p ↦ p.2.2 n)) ∘
      fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω) := by
    ext ω; simp [highSnrOtsBku_apply, highSnrRatio_apply]
  rw [hcomp]
  exact hR_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

private lemma aemeasurable_highSnrOtsBka_aux {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (highSnrOtsBka B SD SE) P := by
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hg_sum : highSnrOtsBka b0 d0 e0 = fun p ↦
      ∑ A : Finset (Fin N),
        if p.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then
            let nStar := argMaxFinset A hA fun n ↦ d0 n p / e0 n p
            d0 nStar p / e0 nStar p
          else 1)
        else 0 := by
    ext p
    have huniq := (activeTransmitters_eq_iff p.1 (activeTransmitters b0 p)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 p)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huniq h, highSnrOtsBka_apply]
      simp_rw [highSnrRatio_apply]
    · intro A _ hne
      exact ite_eq_right_iff.mpr fun heq ↦
        absurd ((activeTransmitters_eq_iff p.1 A).mpr heq).symm hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hg_meas : Measurable (highSnrOtsBka b0 d0 e0) := by
    rw [hg_sum]
    refine Finset.measurable_sum Finset.univ fun A _ ↦
      Measurable.ite (measurable_fst (measurableSet_singleton _)) ?_ measurable_const
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceDIte]
      let ratio0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ d0 n p / e0 n p
      have hratio0_meas : ∀ n : Fin N, Measurable (ratio0 n) := fun n ↦
        ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).div
          ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
      let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMaxFinset A hA fun n ↦ ratio0 n p
      have hsel_meas : Measurable sel := measurable_argMaxFinset A hA hratio0_meas
      have hcoord : ∀ f : Fin N → CanonicalChannelTuple N → ℝ, (∀ n, Measurable (f n)) →
          Measurable (fun p : CanonicalChannelTuple N ↦ f (sel p) p) := fun f hf u hu ↦ by
        have hpre : (fun p : CanonicalChannelTuple N ↦ f (sel p) p) ⁻¹' u =
            ⋃ n : Fin N, (f n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
        rw [hpre]
        exact MeasurableSet.iUnion fun n ↦ (hf n hu).inter (hsel_meas (measurableSet_singleton n))
      exact (hcoord d0 fun n ↦ (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
        |>.div
        (hcoord e0 fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
    · simp only [hA, ↓reduceDIte]; exact measurable_const
  have hcomp : highSnrOtsBka B SD SE = highSnrOtsBka b0 d0 e0 ∘
      fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω) := by
    ext ω; simp [highSnrOtsBka_apply, highSnrRatio_apply, activeTransmitters_apply, b0, d0, e0]
  rw [hcomp]
  exact hg_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

private lemma ae_nonneg_highSnrOts_of_laws {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {SD SE : Fin N → Ω → ℝ} {lamD : ℝ} {lamE : Fin K → ℝ}
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, ∀ n : Fin N, 0 ≤ SD n ω / SE n ω := by
  have hD : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SD n ω :=
    ae_all_iff.mpr fun n ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hSD_law n)
  have hE : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SE n ω :=
    ae_all_iff.mpr fun n ↦ ae_of_ae_map (hSE_law n).aemeasurable (by
      rw [(hSE_law n).map_eq]; exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE)
  filter_upwards [hD, hE] with ω hDω hEω n
  exact div_nonneg (hDω n).le (hEω n).le

/-! ### General-$K$ High-SNR OTS ESR Closed Forms (Repaired Eqs. `ERG_OTS_without_high` &
`erg_asym_ots_with`) -/

/-- Exact general-$K$ high-SNR ergodic secrecy rate for `OTS-BKU` (Section VII-C, repaired
`\label{ERG_OTS_without_high}`). -/
theorem esr_highSnrOtsBku_eq {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (highSnrOtsBku B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s *
          (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
            ∑ k : Fin K,
              (-otsPoleRes (fun k ↦ lamE k / lamD) i k 1 * Real.log (1 + lamE k / lamD) +
                ∑ j ∈ Finset.Icc 2 (i k),
                  otsPoleRes (fun k ↦ lamE k / lamD) i k j /
                    (((j - 1 : ℕ) : ℝ) * (1 + lamE k / lamD) ^ (j - 1))) := by
  let a : Fin K → ℝ := fun k ↦ lamE k / lamD
  have ha_pos : ∀ k, 0 < a k := fun k ↦ div_pos (hlamE_pos k) hlamD
  have ha_inj : Function.Injective a := fun k₁ k₂ h ↦ hlamE_inj ((div_left_inj₀ hlamD.ne').mp h)
  let cBku : ℕ → (Fin K → ℕ) → ℝ := fun n i ↦
    (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s *
      (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k)
  let term : ℕ → (Fin K → ℕ) → ℝ → ℝ := fun n i x ↦
    cBku n i * (1 / (x * ∏ k : Fin K, (x + a k) ^ i k))
  have hterm_int : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ multiIndexSet K n,
      IntegrableOn (term n i) (Ioi 1) := fun n hn i hi ↦ by
    have hi_pos : 0 < ∑ k : Fin K, i k :=
      (mem_multiIndexSet.mp hi).symm ▸ (by have := (Finset.mem_Icc.mp hn).1; omega)
    exact (integrableOn_highSnr_ots_kernel ha_pos hi_pos).const_mul (cBku n i)
  have houter_int : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun x : ℝ ↦ ∑ i ∈ multiIndexSet K n, term n i x) (Ioi 1) :=
    fun n hn ↦ integrableOn_finset_sum_set _ (hterm_int n hn)
  have hcongr : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (highSnrOtsBku B SD SE)) x) / x =
        ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n, term n i x := by
    intro x (hx : 1 < x)
    rw [cdf_highSnrOtsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc s * ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n) / x
        = s * (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
            ((∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n / x) := by ring
      _ = ∑ i ∈ multiIndexSet K n, term n i x := by
          rw [sum_highSnr_ots_cdf_tail_div_eq hlamD n lamE, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [term, cBku, a]; ring
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (highSnrOtsBku B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    (integrableOn_finset_sum_set _ houter_int).congr_fun
      (fun x hx ↦ (hcongr x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_highSnrOtsBku_aux (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ highSnrOtsBku B SD SE ω := by
    filter_upwards [ae_nonneg_highSnrOts_of_laws hSD_law hSE_law] with ω hω
    simp only [highSnrOtsBku_apply, highSnrRatio_apply]
    split_ifs <;> [exact hω _; exact zero_le_one]
  rw [esr_eq_integral_cdf hmeas hnonneg hint, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finset_sum_set _ houter_int, one_div]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finset_sum_set _ (hterm_int n hn)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_pos : 0 < ∑ k : Fin K, i k :=
    (mem_multiIndexSet.mp hi).symm ▸ (by have := (Finset.mem_Icc.mp hn).1; omega)
  dsimp only [term]
  rw [integral_const_mul, integral_highSnr_ots_kernel ha_pos ha_inj hi_pos]

/-- Exact general-$K$ high-SNR ergodic secrecy rate for `OTS-BKA` (Section VII-C, repaired
`\label{erg_asym_ots_with}`). -/
theorem esr_highSnrOtsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    esr P (highSnrOtsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
          (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k) *
            ∑ k : Fin K,
              (-otsPoleRes (fun k ↦ lamE k / lamD) i k 1 * Real.log (1 + lamE k / lamD) +
                ∑ j ∈ Finset.Icc 2 (i k),
                  otsPoleRes (fun k ↦ lamE k / lamD) i k j /
                    (((j - 1 : ℕ) : ℝ) * (1 + lamE k / lamD) ^ (j - 1))) := by
  let a : Fin K → ℝ := fun k ↦ lamE k / lamD
  have ha_pos : ∀ k, 0 < a k := fun k ↦ div_pos (hlamE_pos k) hlamD
  have ha_inj : Function.Injective a := fun k₁ k₂ h ↦ hlamE_inj ((div_left_inj₀ hlamD.ne').mp h)
  let cBka : ℕ → (Fin K → ℕ) → ℝ := fun n i ↦
    (Nat.choose N n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
      (∏ k : Fin K, (hypoDistinctPDFWeight lamE k / lamD) ^ i k)
  let term : ℕ → (Fin K → ℕ) → ℝ → ℝ := fun n i x ↦
    cBka n i * (1 / (x * ∏ k : Fin K, (x + a k) ^ i k))
  have hterm_int : ∀ n ∈ Finset.Icc 1 N, ∀ i ∈ multiIndexSet K n,
      IntegrableOn (term n i) (Ioi 1) := fun n hn i hi ↦ by
    have hi_pos : 0 < ∑ k : Fin K, i k :=
      (mem_multiIndexSet.mp hi).symm ▸ (by have := (Finset.mem_Icc.mp hn).1; omega)
    exact (integrableOn_highSnr_ots_kernel ha_pos hi_pos).const_mul (cBka n i)
  have houter_int : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun x : ℝ ↦ ∑ i ∈ multiIndexSet K n, term n i x) (Ioi 1) :=
    fun n hn ↦ integrableOn_finset_sum_set _ (hterm_int n hn)
  have hcongr : ∀ x ∈ Ioi (1 : ℝ),
      (1 - cdf (P.map (highSnrOtsBka B SD SE)) x) / x =
        ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n, term n i x := by
    intro x (hx : 1 < x)
    rw [cdf_highSnrOtsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
      hSE_indep hSE_law hB_SDSE hSD_BSE hx.le]
    simp only [sub_sub_cancel, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
          (∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n / x
        = (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * s ^ n *
            ((∑ k : Fin K, hypoDistinctPDFWeight lamE k / (lamD * x + lamE k)) ^ n / x) := by ring
      _ = ∑ i ∈ multiIndexSet K n, term n i x := by
          rw [sum_highSnr_ots_cdf_tail_div_eq hlamD n lamE, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [term, cBka, a]; ring
  have hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map (highSnrOtsBka B SD SE)) x) / x)
      (volume.restrict (Ioi 1)) :=
    (integrableOn_finset_sum_set _ houter_int).congr_fun
      (fun x hx ↦ (hcongr x hx).symm) measurableSet_Ioi
  have hmeas := aemeasurable_highSnrOtsBka_aux (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ highSnrOtsBka B SD SE ω := by
    filter_upwards [ae_nonneg_highSnrOts_of_laws hSD_law hSE_law] with ω hω
    simp only [highSnrOtsBka_apply, highSnrRatio_apply]
    split_ifs <;> [exact hω _; exact zero_le_one]
  rw [esr_eq_integral_cdf hmeas hnonneg hint, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finset_sum_set _ houter_int, one_div]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finset_sum_set _ (hterm_int n hn)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_pos : 0 < ∑ k : Fin K, i k :=
    (mem_multiIndexSet.mp hi).symm ▸ (by have := (Finset.mem_Icc.mp hn).1; omega)
  dsimp only [term]
  rw [integral_const_mul, integral_highSnr_ots_kernel ha_pos ha_inj hi_pos]

/-! ### Case-1 Counterexamples to Literal Printed OTS High-SNR ESR Equations -/

private lemma measurable_sumLinks_ots (N K : ℕ) :
    Measurable (fun (g : Fin N → Fin K → ℝ) n ↦ ∑ k : Fin K, g n k) :=
  Measurable.of_eval fun n ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).comp (measurable_pi_apply n)

/-- Case-1 counterexample to the literal printed general-$K$ high-SNR OTS-BKU ESR expression
(`\label{ERG_OTS_without_high}`, `BACKHAUL_BW.tex:1042-1045`): at $N = 1$, $K = 1$, $s = 1$,
$\lambda_{\mathrm{D}} = 1$, and $\lambda_{\mathrm{E}}^{(1)} = 1$, the true high-SNR OTS-BKU ESR
is $1$, whereas the literal printed expression with $\ln(\lambda_{\mathrm{E}}^{(1)} /
\lambda_{\mathrm{D}})$ evaluates to $0$. -/
theorem counterexample_erg_ots_without_high_literal :
    let lamE : Fin 1 → ℝ := ![1]
    let P := canonicalBackhaulMeasure 1 1 1 1 lamE
    let literalRhs : ℝ := (1 / Real.log 2) *
      ∑ n ∈ Finset.Icc 1 1, ∑ i ∈ multiIndexSet 1 n,
        (Nat.choose 1 n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * (1 : ℝ) *
          (∏ k : Fin 1, (hypoDistinctPDFWeight lamE k / 1) ^ i k) *
            ∑ k : Fin 1, Real.log (lamE k / 1) / ((lamE k / 1) ^ i k)
    esr P (highSnrOtsBku (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
        (canonicalBackhaulSE 1 1)) = 1 ∧
      literalRhs = 0 ∧
      esr P (highSnrOtsBku (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
        (canonicalBackhaulSE 1 1)) ≠ literalRhs := by
  have hlamE_pos : ∀ k : Fin 1, 0 < (![1] : Fin 1 → ℝ) k := Fin.forall_fin_one.mpr zero_lt_one
  have hlamE_inj : Function.Injective (![1] : Fin 1 → ℝ) := fun i j _ ↦ Subsingleton.elim i j
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure 1 1 zero_le_one le_rfl zero_lt_one
    hlamE_pos
  have hesr_raw := esr_highSnrOtsBku_eq zero_le_one le_rfl zero_lt_one hlamE_pos hlamE_inj
    (iIndepFun_canonicalBackhaulB 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (hasLaw_canonicalBackhaulB 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (iIndepFun_canonicalBackhaulSD 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (hasLaw_canonicalBackhaulSD 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (iIndepFun_canonicalBackhaulSE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (hasLaw_canonicalBackhaulSE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    ((indepFun_canonicalBackhaul_B_SD_SE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos).comp
      measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 1 1)))
    ((indepFun_canonicalBackhaul_SD_B_SE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos).comp
      measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 1 1)))
  have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  have hres0 : otsZeroRes (fun k : Fin 1 ↦ (![1] : Fin 1 → ℝ) k / 1) (fun _ ↦ 1) +
      otsPoleRes (fun k : Fin 1 ↦ (![1] : Fin 1 → ℝ) k / 1) (fun _ ↦ 1) 0 1 = 0 := by
    simpa [Fin.sum_univ_one] using otsZeroRes_add_sum_otsPoleRes_one
      (a := fun k : Fin 1 ↦ (![1] : Fin 1 → ℝ) k / 1)
      (fun k ↦ by fin_cases k; norm_num) (fun i j _ ↦ Subsingleton.elim i j)
      (i := fun _ ↦ 1) (by simp)
  have hpole : otsPoleRes (fun k : Fin 1 ↦ (![1] : Fin 1 → ℝ) k / 1) (fun _ ↦ 1) 0 1 = -1 := by
    have hz : otsZeroRes (fun k : Fin 1 ↦ (![1] : Fin 1 → ℝ) k / 1) (fun _ ↦ 1) = 1 := by
      simp [otsZeroRes_apply]
    linarith
  have hesr : esr (canonicalBackhaulMeasure 1 1 1 1 ![1])
      (highSnrOtsBku (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
        (canonicalBackhaulSE 1 1)) = 1 := by
    rw [hesr_raw]
    simp only [Finset.Icc_self, Finset.sum_singleton, multiIndexSet_fin1, Fin.sum_univ_one]
    rw [hpole]
    simp only [hypoDistinctPDFWeight_apply, Fin.prod_univ_one, Matrix.cons_val_zero, hcard,
      Finset.prod_empty, div_one, pow_one, multiCoeff_fin1, Nat.choose_self, Nat.cast_one, one_mul,
      mul_one, neg_neg, Finset.Icc_eq_empty (by norm_num : ¬2 ≤ 1), Finset.sum_empty, add_zero]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    norm_num [hlog2]
  have hlit : (1 / Real.log 2) *
      ∑ n ∈ Finset.Icc 1 1, ∑ i ∈ multiIndexSet 1 n,
        (Nat.choose 1 n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * (1 : ℝ) *
          (∏ k : Fin 1, (hypoDistinctPDFWeight ![1] k / 1) ^ i k) *
            ∑ k : Fin 1, Real.log ((![1] : Fin 1 → ℝ) k / 1) / (((![1] : Fin 1 → ℝ) k / 1) ^ i k) =
      0 := by simp
  exact ⟨hesr, hlit, by rw [hesr, hlit]; norm_num⟩

/-- Case-1 counterexample to the literal printed general-$K$ high-SNR OTS-BKA ESR expression
(`\label{erg_asym_ots_with}`, `BACKHAUL_BW.tex:1050-1052`): at $N = 1$, $K = 1$, $s = 1$,
$\lambda_{\mathrm{D}} = 1$, and $\lambda_{\mathrm{E}}^{(1)} = 2$, the true high-SNR OTS-BKA ESR
is $\ln 3 / \ln 2$, whereas the literal printed expression (missing the weight product and using
$\ln(\lambda_{\mathrm{E}}^{(1)} / \lambda_{\mathrm{D}})$) evaluates to $1 / 2$. -/
theorem counterexample_erg_asym_ots_with_literal :
    let lamE : Fin 1 → ℝ := ![2]
    let P := canonicalBackhaulMeasure 1 1 1 1 lamE
    let literalRhs : ℝ := (1 / Real.log 2) *
      ∑ n ∈ Finset.Icc 1 1, ∑ i ∈ multiIndexSet 1 n, ∑ _k' : Fin 1,
        (Nat.choose 1 n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * (1 : ℝ) ^ n *
          ∑ k : Fin 1, Real.log (lamE k / 1) / ((lamE k / 1) ^ i k)
    esr P (highSnrOtsBka (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
        (canonicalBackhaulSE 1 1)) = Real.log 3 / Real.log 2 ∧
      literalRhs = 1 / 2 ∧
      esr P (highSnrOtsBka (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
        (canonicalBackhaulSE 1 1)) ≠ literalRhs := by
  have hlamE_pos : ∀ k : Fin 1, 0 < (![2] : Fin 1 → ℝ) k := Fin.forall_fin_one.mpr two_pos
  have hlamE_inj : Function.Injective (![2] : Fin 1 → ℝ) := fun i j _ ↦ Subsingleton.elim i j
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure 1 1 zero_le_one le_rfl zero_lt_one
    hlamE_pos
  have hesr_raw := esr_highSnrOtsBka_eq zero_le_one le_rfl zero_lt_one hlamE_pos hlamE_inj
    (iIndepFun_canonicalBackhaulB 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (hasLaw_canonicalBackhaulB 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (iIndepFun_canonicalBackhaulSD 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (hasLaw_canonicalBackhaulSD 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (iIndepFun_canonicalBackhaulSE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    (hasLaw_canonicalBackhaulSE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos)
    ((indepFun_canonicalBackhaul_B_SD_SE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos).comp
      measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 1 1)))
    ((indepFun_canonicalBackhaul_SD_B_SE 1 1 zero_le_one le_rfl zero_lt_one hlamE_pos).comp
      measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 1 1)))
  have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  have hres0 : otsZeroRes (fun k : Fin 1 ↦ (![2] : Fin 1 → ℝ) k / 1) (fun _ ↦ 1) +
      otsPoleRes (fun k : Fin 1 ↦ (![2] : Fin 1 → ℝ) k / 1) (fun _ ↦ 1) 0 1 = 0 := by
    simpa [Fin.sum_univ_one] using otsZeroRes_add_sum_otsPoleRes_one
      (a := fun k : Fin 1 ↦ (![2] : Fin 1 → ℝ) k / 1)
      (fun k ↦ by fin_cases k; norm_num) (fun i j _ ↦ Subsingleton.elim i j)
      (i := fun _ ↦ 1) (by simp)
  have hpole : otsPoleRes (fun k : Fin 1 ↦ (![2] : Fin 1 → ℝ) k / 1)
      (fun _ ↦ 1) 0 1 = -(1 / 2) := by
    have hz : otsZeroRes (fun k : Fin 1 ↦ (![2] : Fin 1 → ℝ) k / 1) (fun _ ↦ 1) = 1 / 2 := by
      simp [otsZeroRes_apply]
    linarith
  have hesr : esr (canonicalBackhaulMeasure 1 1 1 1 ![2])
      (highSnrOtsBka (canonicalBackhaulB 1 1) (canonicalBackhaulSD 1 1)
        (canonicalBackhaulSE 1 1)) = Real.log 3 / Real.log 2 := by
    rw [hesr_raw]
    simp only [Finset.Icc_self, Finset.sum_singleton, multiIndexSet_fin1, Fin.sum_univ_one]
    rw [hpole]
    simp only [hypoDistinctPDFWeight_apply, Fin.prod_univ_one, Matrix.cons_val_zero, hcard,
      Finset.prod_empty, div_one, pow_one, multiCoeff_fin1, Nat.choose_self, Nat.cast_one, one_mul,
      mul_one, neg_neg, Finset.Icc_eq_empty (by norm_num : ¬2 ≤ 1), Finset.sum_empty, add_zero]
    norm_num; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlit : (1 / Real.log 2) *
      ∑ n ∈ Finset.Icc 1 1, ∑ i ∈ multiIndexSet 1 n, ∑ _k' : Fin 1,
        (Nat.choose 1 n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * (1 : ℝ) ^ n *
          ∑ k : Fin 1, Real.log ((![2] : Fin 1 → ℝ) k / 1) / (((![2] : Fin 1 → ℝ) k / 1) ^ i k) =
      1 / 2 := by
    simp only [Finset.Icc_self, Finset.sum_singleton, multiIndexSet_fin1, Fin.sum_univ_one,
      Matrix.cons_val_zero, div_one, pow_one, multiCoeff_fin1, Nat.choose_self, Nat.cast_one,
      one_mul, mul_one]
    field_simp [hlog2.ne']; ring
  have hne : Real.log 3 / Real.log 2 ≠ 1 / 2 := by
    have hgt1 : 1 < Real.log 3 / Real.log 2 :=
      (one_lt_div hlog2).mpr (Real.log_lt_log two_pos (by norm_num))
    linarith
  exact ⟨hesr, hlit, by rw [hesr, hlit]; exact hne⟩

/-! ### General $N \ge 1$ and BKA $K = 1$ Power-Offset Comparisons (`BACKHAUL_BW.tex:1091`) -/

private lemma sum_choose_neg_one_pow_harmonic (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), (Nat.choose (m + 1) k : ℝ) * (-1 : ℝ) ^ k * harmonicReal k =
      -(((m + 1 : ℕ) : ℝ))⁻¹ := by
  have hrec : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℝ) * (-1 : ℝ) ^ k * harmonicReal k =
        -∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹ := fun n ↦ by
    have hh0 : harmonicReal 0 = 0 := by simp [harmonicReal_apply]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, hh0, mul_zero, add_zero]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) * harmonicReal (j + 1) =
        (∑ j ∈ Finset.range (n + 1),
          (Nat.choose n (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) * harmonicReal (j + 1)) +
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * (-1 : ℝ) ^ (j + 1) * harmonicReal (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    have h1 : ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) * harmonicReal (j + 1) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * harmonicReal k := by
      have htop : (Nat.choose n (n + 1) : ℝ) = 0 := by simp
      rw [Finset.sum_range_succ, htop, zero_mul, zero_mul, add_zero, Finset.sum_range_succ']
      simp [harmonicReal_apply]
    have h2 : ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * (-1 : ℝ) ^ (j + 1) * harmonicReal (j + 1) =
        -(∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (-1 : ℝ) ^ j * harmonicReal j) -
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hh : harmonicReal (j + 1) = harmonicReal j + (((j + 1 : ℕ) : ℝ))⁻¹ := by
        simp [harmonicReal_apply, Finset.sum_range_succ]
      rw [hh, pow_succ]; ring
    rw [hsplit, h1, h2]; ring
  rw [hrec m]
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹ = 1 := by
    rw [Finset.mul_sum]
    have hterm : ∑ j ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) *
        ((Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹) =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1) (j + 1) : ℝ) * (-1 : ℝ) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hch : ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) =
          (Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m j
      have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc ((m + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹)
          = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) * (((j + 1 : ℕ) : ℝ))⁻¹ * (-1 : ℝ) ^ j := by
            ring
        _ = (Nat.choose (m + 1) (j + 1) : ℝ) * (-1 : ℝ) ^ j := by rw [hch]; field_simp [hj_ne]
    rw [hterm]
    have hbin : ((-1 : ℝ) + 1) ^ (m + 1) =
        1 - ∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1) (j + 1) : ℝ) * (-1 : ℝ) ^ j := by
      rw [add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at hbin
    linarith
  calc -(∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹)
      = -((((m + 1 : ℕ) : ℝ))⁻¹ * (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ))⁻¹)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    _ = -(((m + 1 : ℕ) : ℝ))⁻¹ := by rw [hmul, mul_one]

private lemma sum_Icc_choose_neg_one_pow_harmonic (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * harmonicReal (n - 1) =
      -harmonicReal (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp [harmonicReal_apply]
  | succ m hm ih =>
    have hIcc_eq : ∀ r : ℕ, ∀ f : ℕ → ℝ,
        ∑ n ∈ Finset.Icc 1 r, f n = ∑ k ∈ Finset.range r, f (k + 1) := fun r f ↦ by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega)
      · intro _ hn₁ _ hn₂ h; have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro n hn; have := (Finset.mem_Icc.mp hn).1; congr 1; omega
    have hstep : ∑ n ∈ Finset.Icc 1 (m + 1),
        (Nat.choose (m + 1) n : ℝ) * (-1 : ℝ) ^ (n + 1) * harmonicReal (n - 1) =
        (∑ n ∈ Finset.Icc 1 m, (Nat.choose m n : ℝ) * (-1 : ℝ) ^ (n + 1) * harmonicReal (n - 1)) +
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (-1 : ℝ) ^ k * harmonicReal k := by
      rw [hIcc_eq (m + 1), hIcc_eq m]
      simp only [Nat.add_sub_cancel]
      have hpascal : ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1 + 1) * harmonicReal k =
          (∑ k ∈ Finset.range (m + 1),
            (Nat.choose m (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1 + 1) * harmonicReal k) +
          ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (-1 : ℝ) ^ k * harmonicReal k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, pow_succ]; ring
      rw [hpascal]
      congr 1
      have htop : (Nat.choose m (m + 1) : ℝ) = 0 := by simp
      rw [Finset.sum_range_succ, htop, zero_mul, zero_mul, add_zero]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hstep, ih, sum_choose_neg_one_pow_harmonic m']
    simp only [Nat.add_sub_cancel, harmonicReal_apply, Finset.sum_range_succ, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma log_le_harmonicReal_sub_one (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ harmonicReal (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp [harmonicReal_apply]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ ((m : ℝ))⁻¹ := by
      have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + ((m : ℝ))⁻¹ := by
        push_cast; field_simp [hm_pos.ne']
      rw [← Real.log_div (by positivity) hm_pos.ne', hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ((m : ℝ))⁻¹)]
    have hh : harmonicReal m = harmonicReal (m - 1) + ((m : ℝ))⁻¹ := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp [harmonicReal_apply, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]; linarith

private lemma exp_mul_expIntegralE1_add_gamma_add_log_pos_aux {x : ℝ} (hx : 0 < x) :
    0 < Real.exp x * Real.expIntegralE1 x + Real.eulerMascheroniConstant + Real.log x := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp t * Real.expIntegralE1 t + Real.eulerMascheroniConstant + Real.log t
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (Real.exp t * Real.expIntegralE1 t) t := by
    intro t (ht : 0 < t)
    have h1 := (Real.hasDerivAt_exp t).mul (Real.hasDerivAt_expIntegralE1 ht)
    have h2 := (h1.add_const Real.eulerMascheroniConstant).add (Real.hasDerivAt_log ht.ne')
    convert h2 using 1
    have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcancel : Real.exp t * (-Real.exp (-t) / t) + t⁻¹ = 0 := by
      rw [mul_div_assoc', mul_neg, hexp_mul, neg_div, one_div, neg_add_cancel]
    linarith
  have hmono : StrictMonoOn f (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]
    exact mul_pos (Real.exp_pos t) (Real.expIntegralE1_pos ht)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using tendsto_exp_mul_expIntegralE1_add_log (c := 1) zero_lt_one
  have hx2 : x / 2 ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (half_pos hx)
  have hlt : f (x / 2) < f x := hmono hx2 (Set.mem_Ioi.mpr hx) (by linarith)
  have hle : 0 ≤ f (x / 2) := by
    have hev : ∀ᶠ t in 𝓝[>] 0, f t ≤ f (x / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with t ht
      exact (hmono (Set.mem_Ioi.mpr ht.1) hx2 ht.2).le
    exact le_of_tendsto hlim hev
  exact lt_of_le_of_lt hle hlt

private lemma integrableOn_exp_sub_exp_div {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ (n : ℝ) * Real.exp (-t)) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul n)
      (fun t _ ↦ by simp) measurableSet_Ioi
  refine hexp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hfac : Real.exp (-t) - Real.exp (-((n : ℝ) * t)) =
      Real.exp (-t) * (1 - Real.exp (-(((n : ℝ) - 1) * t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hnonneg : 0 ≤ 1 - Real.exp (-(((n : ℝ) - 1) * t)) := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn1 ht.le))]
  have hle : 1 - Real.exp (-(((n : ℝ) - 1) * t)) ≤ (n : ℝ) * t := by
    linarith [Real.add_one_le_exp (-(((n : ℝ) - 1) * t))]
  rw [hfac, Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-t) * (1 - Real.exp (-(((n : ℝ) - 1) * t))) / t
      ≤ Real.exp (-t) * ((n : ℝ) * t) / t := by gcongr
    _ = (n : ℝ) * Real.exp (-t) := by field_simp [ht.ne']

private lemma integral_Ioi_zero_exp_sub_exp_div {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t = Real.log (n : ℝ) := by
  let f : ℝ → ℝ := fun t ↦ (Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_exp_sub_exp_div hn
  have hseq_dom : Tendsto (fun k : ℕ ↦ ∫ t in Ioi ((((k + 1 : ℕ) : ℝ))⁻¹), f t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    have hbound : Integrable (fun t : ℝ ↦ ‖f t‖) (volume.restrict (Ioi 0)) := hf_int.norm
    have hconv : Tendsto (fun k : ℕ ↦
        ∫ t in Ioi (0 : ℝ), Set.indicator (Ioi ((((k + 1 : ℕ) : ℝ))⁻¹)) f t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
      refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖) ?_ hbound ?_ ?_
      · intro k; exact hf_int.aestronglyMeasurable.indicator measurableSet_Ioi
      · intro k
        filter_upwards with t
        by_cases ht : (((k + 1 : ℕ) : ℝ))⁻¹ < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht), norm_zero]; exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hev : ∀ᶠ k : ℕ in atTop, (((k + 1 : ℕ) : ℝ))⁻¹ < t := by
          have h0 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          exact h0.eventually (gt_mem_nhds ht)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        exact (Set.indicator_of_mem (Set.mem_Ioi.mpr hk) f).symm
    refine hconv.congr fun k ↦ ?_
    have hsub : Ioi ((((k + 1 : ℕ) : ℝ))⁻¹) ⊆ Ioi (0 : ℝ) := fun t ht ↦
      lt_trans (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) ht
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr hsub]
  have heval : ∀ ε : ℝ, 0 < ε →
      ∫ t in Ioi ε, f t = Real.expIntegralE1 ε - Real.expIntegralE1 ((n : ℝ) * ε) := fun ε hε ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : ∫ t in Ioi ε, Real.exp (-((n : ℝ) * t)) / t = Real.expIntegralE1 ((n : ℝ) * ε) := by
      have hcomp := Measure.integral_comp_mul_left
        (Set.indicator (Ioi ((n : ℝ) * ε)) (fun u : ℝ ↦ Real.exp (-u) / u)) (n : ℝ)
      rw [abs_of_pos (inv_pos.mpr hn_pos), smul_eq_mul] at hcomp
      have hcomp' : ∫ t, (n : ℝ) * Set.indicator (Ioi ((n : ℝ) * ε))
          (fun u : ℝ ↦ Real.exp (-u) / u) ((n : ℝ) * t) =
          ∫ u, Set.indicator (Ioi ((n : ℝ) * ε)) (fun u : ℝ ↦ Real.exp (-u) / u) u := by
        rw [integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      have hind : (fun t : ℝ ↦ (n : ℝ) * Set.indicator (Ioi ((n : ℝ) * ε))
          (fun u : ℝ ↦ Real.exp (-u) / u) ((n : ℝ) * t)) =
          Set.indicator (Ioi ε) (fun t : ℝ ↦ Real.exp (-((n : ℝ) * t)) / t) := by
        ext t
        by_cases ht : ε < t
        · have hnt : (n : ℝ) * ε < (n : ℝ) * t := mul_lt_mul_of_pos_left ht hn_pos
          simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hnt)]
          field_simp [hn_pos.ne']
        · have hnt : ¬((n : ℝ) * ε < (n : ℝ) * t) := fun h ↦ ht (lt_of_mul_lt_mul_left h hn_pos.le)
          rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht),
            Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hnt), mul_zero]
      rw [hind, integral_indicator measurableSet_Ioi,
        integral_indicator measurableSet_Ioi] at hcomp'
      rw [hcomp', Real.expIntegralE1_apply]
    have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t) (Ioi ε) :=
      Real.integrableOn_exp_neg_div_Ioi hε
    have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-((n : ℝ) * t)) / t) (Ioi ε) := by
      refine hint1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ε < t)
      have ht0 : 0 < t := hε.trans ht
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
    have hsplit : (fun t : ℝ ↦ f t) =
        fun t : ℝ ↦ Real.exp (-t) / t - Real.exp (-((n : ℝ) * t)) / t := by
      ext t; dsimp only [f]; rw [sub_div]
    rw [hsplit, integral_sub hint1 hint2, ← Real.expIntegralE1_apply, h2]
  have hseq_lim : Tendsto (fun k : ℕ ↦ ∫ t in Ioi ((((k + 1 : ℕ) : ℝ))⁻¹), f t)
      atTop (𝓝 (Real.log (n : ℝ))) := by
    have hε0 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hc := (differentiable_expIntegralSeries.continuous.comp continuous_neg).continuousAt
      (x := (0 : ℝ))
    have hS1 : Tendsto (fun k : ℕ ↦ Real.expIntegralSeries (-(((k + 1 : ℕ) : ℝ))⁻¹))
        atTop (𝓝 0) := by
      have h := hc.tendsto.comp hε0
      change Tendsto (fun k : ℕ ↦ Real.expIntegralSeries (-(((k + 1 : ℕ) : ℝ))⁻¹))
        atTop (𝓝 (Real.expIntegralSeries (-0))) at h
      rw [neg_zero, Real.expIntegralSeries_zero] at h; exact h
    have hS2 : Tendsto (fun k : ℕ ↦ Real.expIntegralSeries (-((n : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹)))
        atTop (𝓝 0) := by
      have hm : Tendsto (fun k : ℕ ↦ (n : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using hε0.const_mul (n : ℝ)
      have h := hc.tendsto.comp hm
      change Tendsto (fun k : ℕ ↦ Real.expIntegralSeries (-((n : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹)))
        atTop (𝓝 (Real.expIntegralSeries (-0))) at h
      rw [neg_zero, Real.expIntegralSeries_zero] at h; exact h
    have hcomb : Tendsto (fun k : ℕ ↦ Real.log (n : ℝ) +
        Real.expIntegralSeries (-((n : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹)) -
        Real.expIntegralSeries (-(((k + 1 : ℕ) : ℝ))⁻¹)) atTop (𝓝 (Real.log (n : ℝ))) := by
      have h := ((tendsto_const_nhds (x := Real.log (n : ℝ))).add hS2).sub hS1
      rwa [add_zero, sub_zero] at h
    refine hcomb.congr fun k ↦ ?_
    have hε : (0 : ℝ) < (((k + 1 : ℕ) : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [heval _ hε, Real.expIntegralE1_eq_series hε,
      Real.expIntegralE1_eq_series (mul_pos hn_pos hε), Real.log_mul hn_pos.ne' hε.ne']
    ring
  exact tendsto_nhds_unique hseq_dom hseq_lim

private lemma integral_Ioi_zero_one_sub_one_sub_exp_pow (m : ℕ) :
    ∫ t in Ioi (0 : ℝ), (1 - (1 - Real.exp (-t)) ^ m) = harmonicReal m := by
  have hterm : ∀ j : ℕ,
      IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ j * Real.exp (-t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) ^ j * Real.exp (-t) = ((j + 1 : ℝ))⁻¹ := fun j ↦ by
    have hint : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ j * Real.exp (-t)) (Ioi 0) := by
      have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
        IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0)
          (fun t _ ↦ by simp) measurableSet_Ioi
      refine hexp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h0 : 0 ≤ 1 - Real.exp (-t) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]
      have h1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (Real.exp_pos (-t)).le (pow_le_one₀ h0 h1)
    refine ⟨hint, ?_⟩
    let G : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) ^ (j + 1) / ((j + 1 : ℝ))
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt G ((1 - Real.exp (-t)) ^ j * Real.exp (-t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).neg.exp)
        change HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (0 - Real.exp (-t) * -1) t at h
        convert h using 1; ring
      have h2 := (h1.pow (j + 1)).div_const ((j + 1 : ℝ))
      convert h2 using 1
      have hj_ne : ((j + 1 : ℝ)) ≠ 0 := by positivity
      push_cast; field_simp [hj_ne]
    have hlim : Tendsto G atTop (𝓝 (((j + 1 : ℝ))⁻¹)) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).pow (j + 1)
      simpa [G, one_div] using h1.div_const ((j + 1 : ℝ))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
    simpa [G] using hftc
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), 1 - (1 - Real.exp (-t)) ^ m =
      ∑ j ∈ Finset.range m, (1 - Real.exp (-t)) ^ j * Real.exp (-t) := fun t _ ↦ by
    have hgeom := geom_sum_mul (1 - Real.exp (-t)) m
    rw [Finset.sum_mul] at hgeom
    have hsub : 1 - Real.exp (-t) - 1 = -Real.exp (-t) := by ring
    rw [hsub] at hgeom
    have hneg : ∑ j ∈ Finset.range m, (1 - Real.exp (-t)) ^ j * (-Real.exp (-t)) =
        -(∑ j ∈ Finset.range m, (1 - Real.exp (-t)) ^ j * Real.exp (-t)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg] at hgeom; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finset_sum_set (Finset.range m) fun j _ ↦ (hterm j).1, harmonicReal_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (hterm j).2

private lemma neg_harmonicReal_le_sum_choose_log (N : ℕ) (hN : 1 ≤ N) :
    -harmonicReal (N - 1) ≤
      ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.log (n : ℝ) := by
  have hint_rhs : ∀ n ∈ Finset.Icc 1 N, IntegrableOn (fun t : ℝ ↦
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        ((Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t)) (Ioi 0) := fun n hn ↦
    (integrableOn_exp_sub_exp_div (Finset.mem_Icc.mp hn).1).const_mul _
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ -(1 - (1 - Real.exp (-t)) ^ (N - 1))) (Ioi 0) := by
    have hcongr : EqOn (fun t : ℝ ↦ -(1 - (1 - Real.exp (-t)) ^ (N - 1)))
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (N - 1), -((1 - Real.exp (-t)) ^ j * Real.exp (-t)))
        (Ioi 0) := fun t _ ↦ by
      dsimp only
      have hgeom := geom_sum_mul (1 - Real.exp (-t)) (N - 1)
      rw [Finset.sum_mul] at hgeom
      have hsub : 1 - Real.exp (-t) - 1 = -Real.exp (-t) := by ring
      rw [hsub] at hgeom
      have h1 : ∑ j ∈ Finset.range (N - 1), -((1 - Real.exp (-t)) ^ j * Real.exp (-t)) =
          ∑ j ∈ Finset.range (N - 1), (1 - Real.exp (-t)) ^ j * (-Real.exp (-t)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hgeom]; ring
    refine (integrableOn_finset_sum_set (Finset.range (N - 1)) fun j _ ↦ ?_).congr_fun hcongr.symm
      measurableSet_Ioi
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
      IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0)
        (fun t _ ↦ by simp) measurableSet_Ioi
    refine (hexp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_).neg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h0 : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]
    have h1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (Real.exp_pos (-t)).le (pow_le_one₀ h0 h1)
  have hle_pt : ∀ t ∈ Ioi (0 : ℝ), -(1 - (1 - Real.exp (-t)) ^ (N - 1)) ≤
      ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        ((Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t) := by
    intro t (ht : 0 < t)
    have hsum1 : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) = 1 := by
      have : NeZero N := ⟨by omega⟩
      have h := one_sub_pow_eq_sum_Icc (1 : ℝ) N
      simp only [sub_self, zero_pow (NeZero.ne N), one_pow, mul_one] at h; linarith
    have hsum_e : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        Real.exp (-((n : ℝ) * t)) = 1 - (1 - Real.exp (-t)) ^ N := by
      have h := one_sub_pow_eq_sum_Icc (Real.exp (-t)) N
      have heq : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          Real.exp (-((n : ℝ) * t)) =
          ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.exp (-t) ^ n :=
        Finset.sum_congr rfl fun n _ ↦ by rw [← Real.exp_nat_mul]; congr 2; ring
      rw [heq]; linarith
    have hcomb : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        ((Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t) =
        -((1 - Real.exp (-t)) * (1 - (1 - Real.exp (-t)) ^ (N - 1))) / t := by
      have h1 : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          ((Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t) =
          ((∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1)) * Real.exp (-t) -
            ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
              Real.exp (-((n : ℝ) * t))) / t := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hsum1, one_mul, hsum_e]
      have hpow : (1 - Real.exp (-t)) ^ N =
        (1 - Real.exp (-t)) * (1 - Real.exp (-t)) ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]; ring
    rw [hcomb]
    have h0 : 0 ≤ 1 - Real.exp (-t) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]
    have h1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
    have hle_t : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have hfac_nn : 0 ≤ 1 - (1 - Real.exp (-t)) ^ (N - 1) := by
      linarith [pow_le_one₀ h0 h1 (n := N - 1)]
    have hprod : (1 - Real.exp (-t)) * (1 - (1 - Real.exp (-t)) ^ (N - 1)) ≤
        t * (1 - (1 - Real.exp (-t)) ^ (N - 1)) := mul_le_mul_of_nonneg_right hle_t hfac_nn
    rw [neg_div, le_neg, neg_neg, div_le_iff₀ ht]; linarith
  have hint_le := setIntegral_mono_on hint_lhs (integrableOn_finset_sum_set _ hint_rhs)
    measurableSet_Ioi hle_pt
  rw [integral_neg, integral_Ioi_zero_one_sub_one_sub_exp_pow (N - 1),
    integral_finset_sum_set _ hint_rhs] at hint_le
  have hrhs_eq : ∑ n ∈ Finset.Icc 1 N, ∫ t in Ioi (0 : ℝ),
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        ((Real.exp (-t) - Real.exp (-((n : ℝ) * t))) / t) =
      ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.log (n : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [integral_const_mul, integral_Ioi_zero_exp_sub_exp_div (Finset.mem_Icc.mp hn).1]
  rwa [hrhs_eq] at hint_le

private lemma offsetOtsBkaK1_eq_convex_combo (N : ℕ) [NeZero N] {s lamE1 : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    offsetOtsBkaK1 N s lamE1 = (1 - (1 - s) ^ N)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * offsetOtsBkuK1 n lamE1 := by
  have hden : 1 - (1 - s) ^ N ≠ 0 := by
    have hpow : (1 - s) ^ N < 1 := pow_lt_one₀ (by linarith) (by linarith) (NeZero.ne N)
    linarith
  have hwt : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n =
      1 - (1 - s) ^ N := by
    have h := sum_Icc_choose_one_sub_pow s 0 N
    have hz : ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * (0 : ℝ) ^ q = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q hq ↦ by
        have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
        simp [zero_pow hq0]
    rw [hz, sub_zero] at h; simp only [one_pow, mul_one] at h; linarith
  have hharm_id : ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (-harmonicReal (n - 1)) =
      ∑ q ∈ Finset.Icc 1 N, (Nat.choose N q : ℝ) * (-1 : ℝ) ^ (q + 1) * s ^ q *
        harmonicReal (q - 1) := by
    have hsub : ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (-harmonicReal (n - 1)) =
        ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
          (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← sum_Icc_choose_neg_one_pow_harmonic n (Finset.mem_Icc.mp hn).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub]
    have hswap : ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) =
        ∑ q ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc q N,
          (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) := by
      have h1 : ∀ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
          (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) =
          ∑ q ∈ Finset.Icc 1 N, if q ≤ n then
            (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
              (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) else 0 := fun n hn ↦ by
        rw [← Finset.sum_filter]; congr 1; ext q
        simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp hn).2; omega
      have h2 : ∀ q ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc q N,
          (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) =
          ∑ n ∈ Finset.Icc 1 N, if q ≤ n then
            (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
              (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) else 0 := fun q hq ↦ by
        rw [← Finset.sum_filter]; congr 1; ext n
        simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp hq).1; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
    rw [hswap]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqN : q ≤ N := (Finset.mem_Icc.mp hq).2
    have hbin : ∑ j ∈ Finset.range (N - q + 1),
        (Nat.choose (N - q) j : ℝ) * s ^ j * (1 - s) ^ (N - q - j) = 1 := by
      have h := add_pow s (1 - s) (N - q)
      rw [add_sub_cancel, one_pow] at h
      calc ∑ j ∈ Finset.range (N - q + 1),
              (Nat.choose (N - q) j : ℝ) * s ^ j * (1 - s) ^ (N - q - j)
          = ∑ j ∈ Finset.range (N - q + 1),
              s ^ j * (1 - s) ^ (N - q - j) * (Nat.choose (N - q) j : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := h.symm
    have hreindex : ∑ n ∈ Finset.Icc q N,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1) =
        ((Nat.choose N q : ℝ) * (-1 : ℝ) ^ (q + 1) * s ^ q * harmonicReal (q - 1)) *
          ∑ j ∈ Finset.range (N - q + 1),
            (Nat.choose (N - q) j : ℝ) * s ^ j * (1 - s) ^ (N - q - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n - q) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega)
      · intro _ hn₁ _ hn₂ h; have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega
      · intro j hj
        exact ⟨q + j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩
      · intro n hn
        have hqn : q ≤ n := (Finset.mem_Icc.mp hn).1
        have hch : (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) =
            (Nat.choose N q : ℝ) * (Nat.choose (N - q) (n - q) : ℝ) := by
          exact_mod_cast Nat.choose_mul hqn
        rw [show N - n = N - q - (n - q) by omega,
          show s ^ n = s ^ q * s ^ (n - q) by rw [← pow_add, Nat.add_sub_of_le hqn]]
        calc (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - q - (n - q)) *
              (s ^ q * s ^ (n - q)) * (-1 : ℝ) ^ (q + 1) * harmonicReal (q - 1)
            = ((Nat.choose N n : ℝ) * (Nat.choose n q : ℝ)) *
                ((1 - s) ^ (N - q - (n - q)) * (s ^ q * s ^ (n - q)) * (-1 : ℝ) ^ (q + 1) *
                  harmonicReal (q - 1)) := by ring
          _ = _ := by rw [hch]; ring
    rw [hreindex, hbin, mul_one]
  have hots_each : ∀ n ∈ Finset.Icc 1 N,
      offsetOtsBkuK1 n lamE1 = Real.log lamE1⁻¹ + (-harmonicReal (n - 1)) := fun n hn ↦ by
    simp only [offsetOtsBkuK1_apply, sum_Icc_choose_neg_one_pow_harmonic n (Finset.mem_Icc.mp hn).1]
  calc offsetOtsBkaK1 N s lamE1
      = Real.log lamE1⁻¹ + (1 - (1 - s) ^ N)⁻¹ * ∑ q ∈ Finset.Icc 1 N,
          (Nat.choose N q : ℝ) * (-1 : ℝ) ^ (q + 1) * s ^ q * harmonicReal (q - 1) := by
        simp only [offsetOtsBkaK1_apply, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (1 - (1 - s) ^ N)⁻¹ * ((1 - (1 - s) ^ N) * Real.log lamE1⁻¹ +
          ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (-harmonicReal (n - 1))) := by
        rw [← hharm_id]; field_simp [hden]
    _ = (1 - (1 - s) ^ N)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * offsetOtsBkuK1 n lamE1 := by
        congr 1
        rw [← hwt, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn ↦ by rw [hots_each n hn]; ring

/-- For every $N \ge 1$ and $\lambda_{\mathrm{E}}^{(1)} > 0$, the high-SNR power offset of
`OTS-BKU` at $K = 1$ is strictly smaller than that of `MIN-ES-BKU` (`BACKHAUL_BW.tex:1091`). -/
theorem offsetOtsBkuK1_lt_offsetMinEsBku {N : ℕ} [NeZero N] {lamE1 : ℝ} (hlamE1 : 0 < lamE1) :
    offsetOtsBkuK1 N lamE1 < offsetMinEsBku N ![lamE1] := by
  have hN : 1 ≤ N := NeZero.one_le
  have hots : offsetOtsBkuK1 N lamE1 = -Real.log lamE1 - harmonicReal (N - 1) := by
    rw [offsetOtsBkuK1_apply, Real.log_inv, sum_Icc_choose_neg_one_pow_harmonic N hN]; ring
  have hmin : offsetMinEsBku N ![lamE1] =
      Real.eulerMascheroniConstant +
        Real.exp ((N : ℝ) * lamE1) * Real.expIntegralE1 ((N : ℝ) * lamE1) := by
    have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    have hNlam : 0 < (N : ℝ) * lamE1 := mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) hlamE1
    simp only [offsetMinEsBku_apply, multiIndexSet_fin1, Finset.sum_singleton, hypoMinWeight_apply,
      tildeLamE_apply, Fin.sum_univ_one, Fin.prod_univ_one, hypoDistinctWeight_apply,
      Matrix.cons_val_zero, hcard, Finset.prod_empty, mul_one, multiCoeff_fin1, Nat.cast_one,
      one_mul, div_self hlamE1.ne', one_pow, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hNlam]
    ring
  have hpos := exp_mul_expIntegralE1_add_gamma_add_log_pos_aux
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) hlamE1)
  rw [Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne N)) hlamE1.ne'] at hpos
  have hlog_le := log_le_harmonicReal_sub_one N hN
  rw [hots, hmin]; linarith

/-- For every $N \ge 1$ and $\lambda_{\mathrm{E}}^{(1)} > 0$, the high-SNR power offset of
`OTS-BKU` at $K = 1$ is strictly smaller than that of `TTS-BKU` (`BACKHAUL_BW.tex:1091`). -/
theorem offsetOtsBkuK1_lt_offsetTtsBku {N : ℕ} [NeZero N] {lamE1 : ℝ} (hlamE1 : 0 < lamE1) :
    offsetOtsBkuK1 N lamE1 < offsetTtsBku N ![lamE1] := by
  have hN : 1 ≤ N := NeZero.one_le
  have hots : offsetOtsBkuK1 N lamE1 = -Real.log lamE1 - harmonicReal (N - 1) := by
    rw [offsetOtsBkuK1_apply, Real.log_inv, sum_Icc_choose_neg_one_pow_harmonic N hN]; ring
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) = 1 := by
    have h := one_sub_pow_eq_sum_Icc (1 : ℝ) N
    simp only [sub_self, zero_pow (NeZero.ne N), one_pow, mul_one] at h; linarith
  have htts : offsetTtsBku N ![lamE1] =
      Real.eulerMascheroniConstant + Real.exp lamE1 * Real.expIntegralE1 lamE1 +
        ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.log (n : ℝ) := by
    have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [offsetTtsBku_apply, Fin.sum_univ_one, hypoDistinctWeight_apply, Fin.prod_univ_one,
      Matrix.cons_val_zero, hcard, Finset.prod_empty, mul_one, div_self hlamE1.ne',
      Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hlamE1]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (Real.log (n : ℝ) - Real.exp lamE1 * -Real.expIntegralE1 lamE1) =
        (∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.log (n : ℝ)) +
        (∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1)) *
          (Real.exp lamE1 * Real.expIntegralE1 lamE1) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hsum1, one_mul]; ring
  have hpos := exp_mul_expIntegralE1_add_gamma_add_log_pos_aux hlamE1
  have hle := neg_harmonicReal_le_sum_choose_log N hN
  rw [hots, htts]; linarith

/-- For every $N \ge 1$, $0 < s \le 1$, and $\lambda_{\mathrm{E}}^{(1)} > 0$, the high-SNR power
offset of `OTS-BKA` at $K = 1$ is strictly smaller than that of `MIN-ES-BKA`
(`BACKHAUL_BW.tex:1091`). -/
theorem offsetOtsBkaK1_lt_offsetMinEsBka {N : ℕ} [NeZero N] {s lamE1 : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hlamE1 : 0 < lamE1) :
    offsetOtsBkaK1 N s lamE1 < offsetMinEsBka N s ![lamE1] := by
  have hden_pos : 0 < 1 - (1 - s) ^ N := by
    linarith [pow_lt_one₀ (by linarith : (0 : ℝ) ≤ 1 - s) (by linarith : 1 - s < 1) (NeZero.ne N)]
  have hmin_eq : offsetMinEsBka N s ![lamE1] = (1 - (1 - s) ^ N)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * offsetMinEsBku n ![lamE1] := by
    rw [offsetMinEsBka_apply]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [multiIndexSet_fin1, Finset.sum_singleton, offsetMinEsBku_apply, hypoMinWeight_apply,
      hypoDistinctWeight_apply, Fin.prod_univ_one, Matrix.cons_val_zero, hcard, Finset.prod_empty,
      mul_one, multiCoeff_fin1, Nat.cast_one, one_mul, div_self hlamE1.ne', one_pow]
  rw [offsetOtsBkaK1_eq_convex_combo N hs0 hs1, hmin_eq]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hden_pos)
  refine Finset.sum_lt_sum (fun n hn ↦ ?_) ⟨N, Finset.mem_Icc.mpr ⟨NeZero.one_le, le_rfl⟩, ?_⟩
  · have : NeZero n := ⟨by have := (Finset.mem_Icc.mp hn).1; omega⟩
    exact mul_le_mul_of_nonneg_left (offsetOtsBkuK1_lt_offsetMinEsBku hlamE1).le
      (by positivity : 0 ≤ (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n)
  · have hwN : 0 < (Nat.choose N N : ℝ) * (1 - s) ^ (N - N) * s ^ N := by simp [pow_pos hs0]
    exact mul_lt_mul_of_pos_left (offsetOtsBkuK1_lt_offsetMinEsBku hlamE1) hwN

/-- For every $N \ge 1$, $0 < s \le 1$, and $\lambda_{\mathrm{E}}^{(1)} > 0$, the high-SNR power
offset of `OTS-BKA` at $K = 1$ is strictly smaller than that of `TTS-BKA`
(`BACKHAUL_BW.tex:1091`). -/
theorem offsetOtsBkaK1_lt_offsetTtsBka {N : ℕ} [NeZero N] {s lamE1 : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hlamE1 : 0 < lamE1) :
    offsetOtsBkaK1 N s lamE1 < offsetTtsBka N s ![lamE1] := by
  have hden_pos : 0 < 1 - (1 - s) ^ N := by
    linarith [pow_lt_one₀ (by linarith : (0 : ℝ) ≤ 1 - s) (by linarith : 1 - s < 1) (NeZero.ne N)]
  have htts_eq : offsetTtsBka N s ![lamE1] = (1 - (1 - s) ^ N)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * offsetTtsBku n ![lamE1] := by
    rw [offsetTtsBka_apply]; congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have : NeZero n := ⟨by have := (Finset.mem_Icc.mp hn).1; omega⟩
    have hsum1 : ∑ q ∈ Finset.Icc 1 n, (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) = 1 := by
      have h := one_sub_pow_eq_sum_Icc (1 : ℝ) n
      simp only [sub_self, zero_pow (NeZero.ne n), one_pow, mul_one] at h; linarith
    have hcard : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [Fin.sum_univ_one, offsetTtsBku_apply, hypoDistinctWeight_apply, Fin.prod_univ_one,
      Matrix.cons_val_zero, hcard, Finset.prod_empty, mul_one, div_self hlamE1.ne']
    have hinner : ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) *
            (Real.eulerMascheroniConstant + Real.log (q : ℝ) -
              Real.exp lamE1 * Real.cauchyExpIntegral (-lamE1)) =
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          ((∑ q ∈ Finset.Icc 1 n, (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1)) *
              Real.eulerMascheroniConstant +
            ∑ q ∈ Finset.Icc 1 n, (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) *
              (Real.log (q : ℝ) - Real.exp lamE1 * Real.cauchyExpIntegral (-lamE1))) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner, hsum1, one_mul]
  rw [offsetOtsBkaK1_eq_convex_combo N hs0 hs1, htts_eq]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hden_pos)
  refine Finset.sum_lt_sum (fun n hn ↦ ?_) ⟨N, Finset.mem_Icc.mpr ⟨NeZero.one_le, le_rfl⟩, ?_⟩
  · have : NeZero n := ⟨by have := (Finset.mem_Icc.mp hn).1; omega⟩
    exact mul_le_mul_of_nonneg_left (offsetOtsBkuK1_lt_offsetTtsBku hlamE1).le
      (by positivity : 0 ≤ (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n)
  · have hwN : 0 < (Nat.choose N N : ℝ) * (1 - s) ^ (N - N) * s ^ N := by simp [pow_pos hs0]
    exact mul_lt_mul_of_pos_left (offsetOtsBkuK1_lt_offsetTtsBku hlamE1) hwN

/-! ### Unconditional Non-Degenerate Joint Witness -/

/-- Unconditional non-degenerate joint witness showing simultaneously that all four $K = 1$
power-offset comparisons hold strictly at $N = 2$, $s = 4/5$, $\lambda_{\mathrm{E}}^{(1)} = 1/4$,
and that both general-$K$ high-SNR OTS ESR closed forms hold at $N = 2$, $K = 3$, $s = 4/5$,
$\lambda_{\mathrm{D}} = 1/10$, $\lambda_{\mathrm{E}} = (1/4, 1/8, 1/20)$. -/
theorem nonvacuity_asymp_ots_general_witness :
    let lamE : Fin 3 → ℝ := ![1 / 4, 1 / 8, 1 / 20]
    let P := canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) lamE
    let B := canonicalBackhaulB 2 3
    let SD := canonicalBackhaulSD 2 3
    let SE := canonicalBackhaulSE 2 3
    offsetOtsBkuK1 2 (1 / 4) < offsetMinEsBku 2 ![1 / 4] ∧
    offsetOtsBkuK1 2 (1 / 4) < offsetTtsBku 2 ![1 / 4] ∧
    offsetOtsBkaK1 2 (4 / 5) (1 / 4) < offsetMinEsBka 2 (4 / 5) ![1 / 4] ∧
    offsetOtsBkaK1 2 (4 / 5) (1 / 4) < offsetTtsBka 2 (4 / 5) ![1 / 4] ∧
    esr P (highSnrOtsBku B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 2, ∑ i ∈ multiIndexSet 3 n,
        (Nat.choose 2 n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * (4 / 5) *
          (∏ k : Fin 3, (hypoDistinctPDFWeight lamE k / (1 / 10)) ^ i k) *
            ∑ k : Fin 3,
              (-otsPoleRes (fun k ↦ lamE k / (1 / 10)) i k 1 *
                  Real.log (1 + lamE k / (1 / 10)) +
                ∑ j ∈ Finset.Icc 2 (i k),
                  otsPoleRes (fun k ↦ lamE k / (1 / 10)) i k j /
                    (((j - 1 : ℕ) : ℝ) * (1 + lamE k / (1 / 10)) ^ (j - 1))) ∧
    esr P (highSnrOtsBka B SD SE) =
      (1 / Real.log 2) * ∑ n ∈ Finset.Icc 1 2, ∑ i ∈ multiIndexSet 3 n,
        (Nat.choose 2 n : ℝ) * (multiCoeff i : ℝ) * (-1 : ℝ) ^ (n + 1) * (4 / 5) ^ n *
          (∏ k : Fin 3, (hypoDistinctPDFWeight lamE k / (1 / 10)) ^ i k) *
            ∑ k : Fin 3,
              (-otsPoleRes (fun k ↦ lamE k / (1 / 10)) i k 1 *
                  Real.log (1 + lamE k / (1 / 10)) +
                ∑ j ∈ Finset.Icc 2 (i k),
                  otsPoleRes (fun k ↦ lamE k / (1 / 10)) i k j /
                    (((j - 1 : ℕ) : ℝ) * (1 + lamE k / (1 / 10)) ^ (j - 1))) := by
  have hs0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hs1 : (4 / 5 : ℝ) ≤ 1 := by norm_num
  have hlamD : (0 : ℝ) < 1 / 10 := by norm_num
  have hlamE1 : (0 : ℝ) < 1 / 4 := by norm_num
  have hlamE_pos : ∀ k : Fin 3, 0 < (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hlamE_inj : Function.Injective (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  let _ := isProbabilityMeasure_canonicalBackhaulMeasure 2 3 hs0.le hs1 hlamD hlamE_pos
  exact ⟨offsetOtsBkuK1_lt_offsetMinEsBku hlamE1,
    offsetOtsBkuK1_lt_offsetTtsBku hlamE1,
    offsetOtsBkaK1_lt_offsetMinEsBka hs0 hs1 hlamE1,
    offsetOtsBkaK1_lt_offsetTtsBka hs0 hs1 hlamE1,
    esr_highSnrOtsBku_eq hs0.le hs1 hlamD hlamE_pos hlamE_inj
      (iIndepFun_canonicalBackhaulB 2 3 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulB 2 3 hs0.le hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSD 2 3 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSD 2 3 hs0.le hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSE 2 3 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSE 2 3 hs0.le hs1 hlamD hlamE_pos)
      ((indepFun_canonicalBackhaul_B_SD_SE 2 3 hs0.le hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 2 3)))
      ((indepFun_canonicalBackhaul_SD_B_SE 2 3 hs0.le hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 2 3))),
    esr_highSnrOtsBka_eq hs0.le hs1 hlamD hlamE_pos hlamE_inj
      (iIndepFun_canonicalBackhaulB 2 3 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulB 2 3 hs0.le hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSD 2 3 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSD 2 3 hs0.le hs1 hlamD hlamE_pos)
      (iIndepFun_canonicalBackhaulSE 2 3 hs0.le hs1 hlamD hlamE_pos)
      (hasLaw_canonicalBackhaulSE 2 3 hs0.le hs1 hlamD hlamE_pos)
      ((indepFun_canonicalBackhaul_B_SD_SE 2 3 hs0.le hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 2 3)))
      ((indepFun_canonicalBackhaul_SD_B_SE 2 3 hs0.le hs1 hlamD hlamE_pos).comp
        measurable_id (measurable_id.prodMap (measurable_sumLinks_ots 2 3)))⟩

end Papers.arxiv_2212_13931
