module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance

/-!
# Probabilistic and Polarity Constructions of Large Incidence-Free Pairs

This module formalizes Section 4 of `main.tex`
(`arXiv:2211.14339v1`) on constructing large equinumerous incidence-free pairs in finite symmetric
incidence structures (SIS):

1. A probabilistic construction showing that every finite symmetric incidence structure of type
   `(v, k, lam)` with `lam ≤ k / (64 * log k)` contains an equinumerous incidence-free pair `(X, Y)`
   of cardinality at least `k * log k / (2 * lam)`.
2. A polarity construction showing that every finite polarity coclique `C` yields an equinumerous
   incidence-free pair `(C, ρ(C))` of size `C.card`.

## Main declarations

- `Papers.arxiv_2211_14339.exists_equinumerous_incidenceFree_of_le_div_log`: probabilistic
  existence of an
  equinumerous incidence-free pair of size at least `k * log k / (2 * lam)` under
  `lam ≤ k / (64 * log k)`.
- `Papers.arxiv_2211_14339.isEquinumerousIncidenceFree_of_polarity_coclique`: polarity coclique to
  equinumerous incidence-free pair bridge.

## Source correspondence

- `main.tex`, Section 4:
  - Proposition `\label{PropProbability}` (`lines 398-430`):
    `Papers.arxiv_2211_14339.exists_equinumerous_incidenceFree_of_le_div_log`.
  - Lemma `\label{LemIncidencFreeFromPolarity}` (`lines 457-459`):
    `Papers.arxiv_2211_14339.isEquinumerousIncidenceFree_of_polarity_coclique`.

## Formalization Notes

None (the statement of Proposition `\label{PropProbability}` holds as stated; our proof uses
sampling probability `p = 3 * log k / (5 * k)` and keeps the diagonal terms in `Var(|Y|)` so the
numerical inequalities close rigorously).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval

namespace Papers.arxiv_2211_14339

/-! ### Auxiliary analytic bounds for the probabilistic construction -/

private lemma k_ge_355_and_log_ge {k lam : ℕ} (hlam1 : 1 ≤ lam)
    (hlam : (lam : ℝ) ≤ (k : ℝ) / (64 * Real.log (k : ℝ))) :
    355 ≤ k ∧ (5.545 : ℝ) ≤ Real.log (k : ℝ) := by
  have hlam_pos : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
  have hlog_pos : 0 < Real.log (k : ℝ) := by
    by_contra hle
    push Not at hle
    have hdiv_nonpos : (k : ℝ) / (64 * Real.log (k : ℝ)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (by linarith)
    linarith
  have hk_gt_one : (1 : ℝ) < (k : ℝ) := by
    by_contra hle
    push Not at hle
    have hk_nat : k ≤ 1 := by exact_mod_cast hle
    interval_cases k <;> simp at hlog_pos
  have hk_ge_2 : 2 ≤ k := by
    have : 1 < k := by exact_mod_cast hk_gt_one
    omega
  have h64 : 64 * Real.log (k : ℝ) ≤ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) / (64 * Real.log (k : ℝ)) := hlam_pos.trans hlam
    rwa [le_div_iff₀ (by positivity), one_mul] at h1
  have hlog2 : (0.693147 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_pow : ∀ n : ℕ, (2 ^ n : ℕ) ≤ k → (n : ℝ) * 0.693147 ≤ Real.log (k : ℝ) := by
    intro n hn
    have hpow_le : ((2 : ℝ) ^ n) ≤ (k : ℝ) := by exact_mod_cast hn
    have hlog_mono : Real.log ((2 : ℝ) ^ n) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_mono
    have : (n : ℝ) * 0.693147 ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg n)
    linarith
  have hk45 : 45 ≤ k := by
    have h1 := hlog_pow 1 (by omega)
    have : (44 : ℝ) < (k : ℝ) := by norm_num at h1; linarith
    have : 44 < k := by exact_mod_cast this
    omega
  have hk222 : 222 ≤ k := by
    have h5 := hlog_pow 5 (by omega)
    have : (221 : ℝ) < (k : ℝ) := by norm_num at h5; linarith
    have : 221 < k := by exact_mod_cast this
    omega
  have hk311 : 311 ≤ k := by
    have h7 := hlog_pow 7 (by omega)
    have : (310 : ℝ) < (k : ℝ) := by norm_num at h7; linarith
    have : 310 < k := by exact_mod_cast this
    omega
  have hlog8 : (5.545 : ℝ) ≤ Real.log (k : ℝ) := by
    have h8 := hlog_pow 8 (by omega)
    norm_num at h8
    linarith
  have hk355 : 355 ≤ k := by
    have : (354 : ℝ) < (k : ℝ) := by linarith
    have : 354 < k := by exact_mod_cast this
    omega
  exact ⟨hk355, hlog8⟩

private lemma neg_div_one_sub_le_log_one_sub {p : ℝ} (hp1 : p < 1) :
    -p / (1 - p) ≤ Real.log (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hexp : 1 + p / (1 - p) ≤ Real.exp (p / (1 - p)) := by
    linarith [Real.add_one_le_exp (p / (1 - p))]
  have hinv : 1 + p / (1 - p) = (1 - p)⁻¹ := by
    field_simp [h1p.ne']
    ring
  rw [hinv] at hexp
  have hlog := Real.log_le_log (inv_pos.mpr h1p) hexp
  rw [Real.log_inv, Real.log_exp] at hlog
  have hneg : -p / (1 - p) = -(p / (1 - p)) := by ring
  linarith

private lemma exp_039_ge {t : ℝ} (ht : (5.545 : ℝ) ≤ t) :
    (1.01 : ℝ) * t ≤ Real.exp (0.39 * t) := by
  set u : ℝ := 0.39 * t
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hsum := Real.sum_le_exp_of_nonneg hu 4
  have hexpand : ∑ i ∈ Finset.range 4, u ^ i / (Nat.factorial i : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [hexpand] at hsum
  have hpoly : (1.01 : ℝ) * t ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    dsimp only [u]
    nlinarith [sq_nonneg (t - 5.545)]
  linarith

private lemma exp_neg_two_lt_quarter : Real.exp (-2 : ℝ) < 1 / 4 := by
  rw [Real.exp_neg]
  have hs := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
  have hexpand : ∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (Nat.factorial i : ℝ) = 5 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [hexpand] at hs
  rw [inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
  linarith

private lemma one_sub_pow_ge_exp_neg_061 {k : ℕ} {pVal : ℝ} (hk_pos : (0 : ℝ) < (k : ℝ))
    (hpVal : pVal = (3 / 5 : ℝ) * Real.log (k : ℝ) / (k : ℝ))
    (h1p_ge : (317 / 320 : ℝ) ≤ 1 - pVal) (hlog_pos : 0 < Real.log (k : ℝ)) :
    Real.exp (-(0.61 : ℝ) * Real.log (k : ℝ)) ≤ (1 - pVal) ^ k := by
  have h1p_pos : 0 < 1 - pVal := by linarith
  have hlog1p := neg_div_one_sub_le_log_one_sub (p := pVal) (by linarith)
  have hkp : (k : ℝ) * pVal = (3 / 5 : ℝ) * Real.log (k : ℝ) := by
    rw [hpVal]; field_simp [hk_pos.ne']
  have h1 : (k : ℝ) * (-pVal / (1 - pVal)) ≤ (k : ℝ) * Real.log (1 - pVal) :=
    mul_le_mul_of_nonneg_left hlog1p hk_pos.le
  have h2 : (k : ℝ) * (-pVal / (1 - pVal)) = -((3 / 5 : ℝ) / (1 - pVal)) * Real.log (k : ℝ) := by
    calc (k : ℝ) * (-pVal / (1 - pVal))
        = -((k : ℝ) * pVal) / (1 - pVal) := by ring
      _ = -((3 / 5 : ℝ) * Real.log (k : ℝ)) / (1 - pVal) := by rw [hkp]
      _ = -((3 / 5 : ℝ) / (1 - pVal)) * Real.log (k : ℝ) := by ring
  have hfrac : (3 / 5 : ℝ) / (1 - pVal) ≤ 0.61 := by
    rw [div_le_iff₀ h1p_pos]
    linarith
  have hmul_log : -(0.61 : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (1 - pVal) := by
    rw [h2] at h1
    nlinarith
  calc Real.exp (-(0.61 : ℝ) * Real.log (k : ℝ))
      ≤ Real.exp ((k : ℝ) * Real.log (1 - pVal)) := Real.exp_le_exp.mpr hmul_log
    _ = (1 - pVal) ^ k := by
      rw [Real.exp_nat_mul, Real.exp_log h1p_pos]

private lemma inv_one_sub_pow_lam_le {lam : ℕ} {pVal : ℝ}
    (hp_pos : 0 < pVal) (h1p_ge : (317 / 320 : ℝ) ≤ 1 - pVal)
    (hlam_p : (lam : ℝ) * pVal ≤ 3 / 320) :
    ((1 - pVal) ^ lam)⁻¹ ≤ 1.02 := by
  have h1p_pos : 0 < 1 - pVal := by linarith
  have hlog1p := neg_div_one_sub_le_log_one_sub (p := pVal) (by linarith)
  have harg_le : (lam : ℝ) * (pVal / (1 - pVal)) ≤ 1 / 100 := by
    have h1 : (lam : ℝ) * (pVal / (1 - pVal)) = ((lam : ℝ) * pVal) / (1 - pVal) := by ring
    rw [h1, div_le_iff₀ h1p_pos]
    linarith
  have harg_nn : 0 ≤ (lam : ℝ) * (pVal / (1 - pVal)) := by positivity
  have hpow_ge : Real.exp (-((lam : ℝ) * (pVal / (1 - pVal)))) ≤ (1 - pVal) ^ lam := by
    have hmul : -((lam : ℝ) * (pVal / (1 - pVal))) ≤ (lam : ℝ) * Real.log (1 - pVal) := by
      have h1 := mul_le_mul_of_nonneg_left hlog1p (Nat.cast_nonneg lam)
      have h2 : (lam : ℝ) * (-pVal / (1 - pVal)) = -((lam : ℝ) * (pVal / (1 - pVal))) := by ring
      linarith
    calc Real.exp (-((lam : ℝ) * (pVal / (1 - pVal))))
        ≤ Real.exp ((lam : ℝ) * Real.log (1 - pVal)) := Real.exp_le_exp.mpr hmul
      _ = (1 - pVal) ^ lam := by rw [Real.exp_nat_mul, Real.exp_log h1p_pos]
  have hinv1 : ((1 - pVal) ^ lam)⁻¹ ≤ Real.exp ((lam : ℝ) * (pVal / (1 - pVal))) := by
    have hneg : (Real.exp ((lam : ℝ) * (pVal / (1 - pVal))))⁻¹ ≤ (1 - pVal) ^ lam := by
      rwa [← Real.exp_neg]
    have hinv := inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) hneg
    rwa [inv_inv] at hinv
  have hexp_le : Real.exp ((lam : ℝ) * (pVal / (1 - pVal))) ≤ 1.02 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval harg_nn (by linarith)
    have h2 : (1 : ℝ) / (1 - (lam : ℝ) * (pVal / (1 - pVal))) ≤ 1.02 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact h1.trans h2
  exact hinv1.trans hexp_le

private lemma hv_lower_of_sis {v k lam : ℕ} (hk355 : 355 ≤ k) (hlam1 : 1 ≤ lam)
    (hcount : k * (k - 1) ≤ (v - 1) * lam) :
    (354 / 355 : ℝ) * ((k : ℝ) ^ 2 / (lam : ℝ)) ≤ (v : ℝ) := by
  have hk_real : (355 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk355
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
  have hv_ge_nat : k * (k - 1) ≤ v * lam :=
    hcount.trans (Nat.mul_le_mul_right lam (Nat.sub_le v 1))
  have hv_mul_lam : (k : ℝ) * ((k : ℝ) - 1) ≤ (v : ℝ) * (lam : ℝ) := by
    have hcast : ((k * (k - 1) : ℕ) : ℝ) ≤ ((v * lam : ℕ) : ℝ) := by exact_mod_cast hv_ge_nat
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul] at hcast
    exact hcast
  have hk_sub : (354 / 355 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hmul : (354 / 355 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hprod : (354 / 355 : ℝ) * ((k : ℝ) ^ 2 / (lam : ℝ)) * (lam : ℝ) ≤ (v : ℝ) * (lam : ℝ) := by
    have hcancel : (354 / 355 : ℝ) * ((k : ℝ) ^ 2 / (lam : ℝ)) * (lam : ℝ) =
        (354 / 355 : ℝ) * (k : ℝ) ^ 2 := by field_simp [hlam_pos.ne']
    rw [hcancel]
    linarith
  exact le_of_mul_le_mul_right hprod hlam_pos

private lemma expected_Y_bounds {v k lam : ℕ} {pVal : ℝ}
    (hk355 : 355 ≤ k) (hlog_ge : (5.545 : ℝ) ≤ Real.log (k : ℝ)) (hlam1 : 1 ≤ lam)
    (hlam : (lam : ℝ) ≤ (k : ℝ) / (64 * Real.log (k : ℝ)))
    (hv_lower : (354 / 355 : ℝ) * ((k : ℝ) ^ 2 / (lam : ℝ)) ≤ (v : ℝ))
    (hpVal : pVal = (3 / 5 : ℝ) * Real.log (k : ℝ) / (k : ℝ))
    (h1p_ge : (317 / 320 : ℝ) ≤ 1 - pVal) :
    (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) ≤ (v : ℝ) * (1 - pVal) ^ k ∧
      (1900 : ℝ) ≤ (v : ℝ) * (1 - pVal) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have h1p_pow_ge := one_sub_pow_ge_exp_neg_061 hk_pos hpVal h1p_ge hlog_pos
  have hexp_split : (k : ℝ) * Real.exp (-(0.61 : ℝ) * Real.log (k : ℝ)) =
      Real.exp (0.39 * Real.log (k : ℝ)) := by
    calc (k : ℝ) * Real.exp (-(0.61 : ℝ) * Real.log (k : ℝ))
        = Real.exp (Real.log (k : ℝ)) * Real.exp (-(0.61 : ℝ) * Real.log (k : ℝ)) := by
          rw [Real.exp_log hk_pos]
      _ = Real.exp (Real.log (k : ℝ) + -(0.61 : ℝ) * Real.log (k : ℝ)) :=
          (Real.exp_add _ _).symm
      _ = Real.exp (0.39 * Real.log (k : ℝ)) := by congr 1; ring
  have hexp039 := exp_039_ge hlog_ge
  have hstep1 : (354 / 355 : ℝ) * ((k : ℝ) ^ 2 / (lam : ℝ)) *
      Real.exp (-(0.61 : ℝ) * Real.log (k : ℝ)) ≤ (v : ℝ) * (1 - pVal) ^ k :=
    mul_le_mul hv_lower h1p_pow_ge (Real.exp_pos _).le (by positivity)
  have hstep2 : (354 / 355 : ℝ) * ((k : ℝ) ^ 2 / (lam : ℝ)) *
      Real.exp (-(0.61 : ℝ) * Real.log (k : ℝ)) =
      (354 / 355 : ℝ) * ((k : ℝ) / (lam : ℝ)) * Real.exp (0.39 * Real.log (k : ℝ)) := by
    rw [← hexp_split]; ring
  have hkl_nn : 0 ≤ (k : ℝ) / (lam : ℝ) := by positivity
  have hmain : (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) ≤ (v : ℝ) * (1 - pVal) ^ k := by
    have hmul_exp := mul_le_mul_of_nonneg_left hexp039 hkl_nn
    have heq : (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) = (k : ℝ) / (lam : ℝ) * Real.log (k : ℝ) := by
      ring
    rw [heq]
    rw [hstep2] at hstep1
    nlinarith
  have hbig : (1900 : ℝ) ≤ (v : ℝ) * (1 - pVal) ^ k := by
    have h1 : (lam : ℝ) * (64 * Real.log (k : ℝ)) ≤ (k : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hlam
    have hkl_ge : (64 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) := by
      rw [le_div_iff₀ hlam_pos]; nlinarith
    have hsq : (30 : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
    linarith
  exact ⟨hmain, hbig⟩

/-! ### Bernoulli product-space event, Chernoff, and second-moment helpers -/

private noncomputable abbrev pointProd (P : Type*) [Fintype P] (p : unitInterval) :
    Measure (P → ℕ) :=
  Measure.pi fun _ : P ↦ Ber((1 : ℕ), 0, p)

private def zeroOnEvent {P : Type*} (S : Finset P) : Set (P → ℕ) :=
  {ω : P → ℕ | ∀ x ∈ S, ω x = 0}

private lemma measurableSet_zeroOnEvent {P : Type*} (S : Finset P) :
    MeasurableSet (zeroOnEvent S) := by
  have heq : zeroOnEvent S = ⋂ x ∈ S, {ω : P → ℕ | ω x = 0} := by
    ext ω; simp [zeroOnEvent]
  rw [heq]
  exact Finset.measurableSet_biInter S fun x _ ↦
    (measurable_pi_apply x) (measurableSet_singleton 0)

private lemma measureReal_zeroOnEvent {P : Type*} [Fintype P] (p : unitInterval) (S : Finset P) :
    (pointProd P p).real (zeroOnEvent S) = (1 - (p : ℝ)) ^ S.card := by
  have hind := iIndepFun_eval_pi_bernoulliMeasure P p
  have heq : zeroOnEvent S = ⋂ x ∈ S, {ω : P → ℕ | ω x = 0} := by
    ext ω; simp [zeroOnEvent]
  have hmeas : ∀ x ∈ S,
      MeasurableSet[(inferInstance : MeasurableSpace ℕ).comap (fun ω : P → ℕ ↦ ω x)]
        {ω : P → ℕ | ω x = 0} :=
    fun x _ ↦ ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hprod : pointProd P p (zeroOnEvent S) =
      ∏ x ∈ S, pointProd P p {ω : P → ℕ | ω x = 0} := by
    rw [heq]
    exact hind.meas_biInter hmeas
  rw [measureReal_def, hprod, ENNReal.toReal_prod]
  have hfactor : ∀ x ∈ S, (pointProd P p {ω : P → ℕ | ω x = 0}).toReal = 1 - (p : ℝ) := fun x _ ↦ by
    rw [← measureReal_def]
    exact measureReal_eq_zero_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure p x)
  rw [Finset.prod_congr rfl hfactor, Finset.prod_const]

private lemma zeroOnEvent_inter {P : Type*} [DecidableEq P] (S₁ S₂ : Finset P) :
    zeroOnEvent S₁ ∩ zeroOnEvent S₂ = zeroOnEvent (S₁ ∪ S₂) := by
  ext ω
  simp only [Set.mem_inter_iff, zeroOnEvent, Set.mem_ofPred_eq, Finset.mem_union]
  exact ⟨fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x),
    fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩⟩

private lemma indicator_one_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    MemLp (s.indicator (1 : Ω → ℝ)) 2 μ :=
  memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ s))

private lemma covariance_indicator_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    cov[s.indicator (1 : Ω → ℝ), t.indicator (1 : Ω → ℝ); μ] =
      μ.real (s ∩ t) - μ.real s * μ.real t := by
  rw [covariance_eq_sub (indicator_one_memLp hs) (indicator_one_memLp ht)]
  have hmul : (s.indicator (1 : Ω → ℝ) * t.indicator (1 : Ω → ℝ)) =
      (s ∩ t).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ t <;> simp [Set.indicator, h1, h2]
  rw [hmul, integral_indicator_one (hs.inter ht), integral_indicator_one hs,
    integral_indicator_one ht]

private lemma measureReal_badDeg_eq_zero {P : Type*} [Fintype P] (p : unitInterval) :
    (pointProd P p).real {ω : P → ℕ | ∃ x : P, 1 < ω x} = 0 := by
  have hsub : {ω : P → ℕ | ∃ x : P, 1 < ω x} ⊆ ⋃ x : P, {ω : P → ℕ | 1 < ω x} := by
    intro ω ⟨x, hx⟩; exact Set.mem_iUnion.mpr ⟨x, hx⟩
  have hzero_x : ∀ x : P, pointProd P p {ω : P → ℕ | 1 < ω x} = 0 := fun x ↦ by
    have hlaw := hasLaw_eval_pi_bernoulliMeasure (ι := P) p x
    have hmeas_gt : MeasurableSet {n : ℕ | 1 < n} := MeasurableSet.of_discrete
    rw [hlaw.measure_eq (p := fun n : ℕ ↦ 1 < n) hmeas_gt]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p hmeas_gt (by simp) (by simp)
  have hnull : pointProd P p {ω : P → ℕ | ∃ x : P, 1 < ω x} = 0 :=
    measure_mono_null hsub (measure_iUnion_null hzero_x)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

private lemma chernoff_sumX_lt_quarter {P : Type*} [Fintype P] (p : unitInterval)
    {v : ℕ} (hcardP : Fintype.card P = v) {T : ℝ}
    (hT_le : T ≤ (1 - (1 / 10 : ℝ)) * ((p : ℝ) * (v : ℝ)))
    (hEX_big : (1000 : ℝ) ≤ (p : ℝ) * (v : ℝ)) :
    (pointProd P p).real {ω : P → ℕ | ((∑ x : P, ω x : ℕ) : ℝ) < T} < 1 / 4 := by
  have hlaw : HasLaw (fun ω : P → ℕ ↦ ∑ x : P, ω x) Bin(v, p) (pointProd P p) := by
    simpa only [hcardP] using hasLaw_sum_pi_bernoulliMeasure P p
  have hsub : {ω : P → ℕ | ((∑ x : P, ω x : ℕ) : ℝ) < T} ⊆
      {ω : P → ℕ | ((∑ x : P, ω x : ℕ) : ℝ) ≤ (1 - (1 / 10 : ℝ)) * ((p : ℝ) * (v : ℝ))} :=
    fun _ hω ↦ hω.le.trans hT_le
  have hmono := measureReal_mono hsub (measure_ne_top (pointProd P p) _)
  have hchern := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw (δ := (1 / 10 : ℝ))
    (by norm_num)
  have hexp_lt : Real.exp (-((p : ℝ) * (v : ℝ)) * (1 / 10 : ℝ) ^ 2 / 2) < 1 / 4 := by
    have harg : -((p : ℝ) * (v : ℝ)) * (1 / 10 : ℝ) ^ 2 / 2 ≤ -2 := by linarith
    exact (Real.exp_le_exp.mpr harg).trans_lt exp_neg_two_lt_quarter
  exact (hmono.trans hchern).trans_lt hexp_lt

private lemma cov_zeroOnEvent_le {P : Type*} [Fintype P] [DecidableEq P] (p : unitInterval)
    {S₁ S₂ : Finset P} {k lam : ℕ}
    (h1 : S₁.card = k) (h2 : S₂.card = k) (hinter : (S₁ ∩ S₂).card ≤ lam)
    (hlam_le : lam ≤ 2 * k) (hp_lt : (p : ℝ) < 1)
    (hinv_lam : ((1 - (p : ℝ)) ^ lam)⁻¹ ≤ 1.02) :
    cov[(zeroOnEvent S₁).indicator (1 : (P → ℕ) → ℝ),
      (zeroOnEvent S₂).indicator (1 : (P → ℕ) → ℝ); pointProd P p] ≤
      0.02 * ((1 - (p : ℝ)) ^ k * (1 - (p : ℝ)) ^ k) := by
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
  have h1p_le : 1 - (p : ℝ) ≤ 1 := by linarith [unitInterval.nonneg p]
  rw [covariance_indicator_one (measurableSet_zeroOnEvent S₁) (measurableSet_zeroOnEvent S₂),
    zeroOnEvent_inter, measureReal_zeroOnEvent, measureReal_zeroOnEvent,
    measureReal_zeroOnEvent, h1, h2]
  have hunion_ge : 2 * k - lam ≤ (S₁ ∪ S₂).card := by
    have hcu := Finset.card_union_add_card_inter S₁ S₂
    rw [h1, h2] at hcu
    omega
  have hpow_le : (1 - (p : ℝ)) ^ (S₁ ∪ S₂).card ≤ (1 - (p : ℝ)) ^ (2 * k - lam) :=
    pow_le_pow_of_le_one h1p_pos.le h1p_le hunion_ge
  have hpow_eq : (1 - (p : ℝ)) ^ (2 * k - lam) =
      ((1 - (p : ℝ)) ^ lam)⁻¹ * ((1 - (p : ℝ)) ^ k * (1 - (p : ℝ)) ^ k) := by
    have hpow_add : (1 - (p : ℝ)) ^ (2 * k - lam) * (1 - (p : ℝ)) ^ lam =
        (1 - (p : ℝ)) ^ k * (1 - (p : ℝ)) ^ k := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hlam_le, two_mul]
    have hne0 : (1 - (p : ℝ)) ^ lam ≠ 0 := (pow_pos h1p_pos lam).ne'
    calc (1 - (p : ℝ)) ^ (2 * k - lam)
        = ((1 - (p : ℝ)) ^ (2 * k - lam) * (1 - (p : ℝ)) ^ lam) * ((1 - (p : ℝ)) ^ lam)⁻¹ := by
          field_simp [hne0]
      _ = ((1 - (p : ℝ)) ^ lam)⁻¹ * ((1 - (p : ℝ)) ^ k * (1 - (p : ℝ)) ^ k) := by
          rw [hpow_add, mul_comm]
  have hsq_nn : 0 ≤ (1 - (p : ℝ)) ^ k * (1 - (p : ℝ)) ^ k := by positivity
  have hbound : (1 - (p : ℝ)) ^ (S₁ ∪ S₂).card ≤
      1.02 * ((1 - (p : ℝ)) ^ k * (1 - (p : ℝ)) ^ k) :=
    (hpow_le.trans_eq hpow_eq).trans (mul_le_mul_of_nonneg_right hinv_lam hsq_nn)
  linarith

private lemma chebyshev_sum_indicator_lt_quarter {L : Type*} [Fintype L]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {evB : L → Set Ω} (hmeas : ∀ l : L, MeasurableSet (evB l))
    {q T : ℝ} (hprob : ∀ l : L, μ.real (evB l) = q)
    (hT : 2 * T ≤ (Fintype.card L : ℝ) * q)
    (hbig : (1900 : ℝ) ≤ (Fintype.card L : ℝ) * q)
    (hcne : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ →
      cov[(evB l₁).indicator (1 : Ω → ℝ), (evB l₂).indicator (1 : Ω → ℝ); μ] ≤ 0.02 * (q * q)) :
    μ.real {ω | ∑ l : L, (evB l).indicator (1 : Ω → ℝ) ω < T} < 1 / 4 := by
  classical
  let indB : L → Ω → ℝ := fun l ↦ (evB l).indicator (1 : Ω → ℝ)
  let Z : Ω → ℝ := fun ω ↦ ∑ l : L, indB l ω
  have hmemLp_ind : ∀ l : L, MemLp (indB l) 2 μ := fun l ↦ indicator_one_memLp (hmeas l)
  have hmemLp_Z : MemLp Z 2 μ := memLp_finsetSum Finset.univ fun l _ ↦ hmemLp_ind l
  have hEZ : μ[Z] = (Fintype.card L : ℝ) * q := by
    dsimp only [Z]
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hmemLp_ind l).integrable one_le_two]
    have hterm : ∀ l : L, ∫ ω, indB l ω ∂μ = q := fun l ↦ by
      dsimp only [indB]
      rw [integral_indicator_one (hmeas l), hprob l]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvar_sum : Var[Z; μ] ≤ (Fintype.card L : ℝ) * q + 0.02 * ((Fintype.card L : ℝ) * q) ^ 2 := by
    rw [variance_fun_sum hmemLp_ind]
    have hcov_diag : ∀ l : L, cov[indB l, indB l; μ] ≤ q := fun l ↦ by
      dsimp only [indB]
      rw [covariance_indicator_one (hmeas l) (hmeas l), Set.inter_self, hprob l]
      nlinarith
    have hsum_le : ∑ l₁ : L, ∑ l₂ : L, cov[indB l₁, indB l₂; μ] ≤
        ∑ l₁ : L, ∑ l₂ : L, ((if l₁ = l₂ then q else 0) + 0.02 * (q * q)) := by
      refine Finset.sum_le_sum fun l₁ _ ↦ Finset.sum_le_sum fun l₂ _ ↦ ?_
      by_cases heq : l₁ = l₂
      · subst heq; simp only [ite_true]; nlinarith [hcov_diag l₁]
      · simp only [heq, ite_false, zero_add]; exact hcne heq
    have hdiag : ∑ l₁ : L, ∑ l₂ : L, (if l₁ = l₂ then q else (0 : ℝ)) =
        (Fintype.card L : ℝ) * q := by simp [Finset.sum_ite_eq]
    have hoff : ∑ _l₁ : L, ∑ _l₂ : L, (0.02 : ℝ) * (q * q) =
        0.02 * ((Fintype.card L : ℝ) * q) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hrhs : ∑ l₁ : L, ∑ l₂ : L, ((if l₁ = l₂ then q else 0) + 0.02 * (q * q)) =
        (Fintype.card L : ℝ) * q + 0.02 * ((Fintype.card L : ℝ) * q) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]; rw [hdiag, hoff]
    rwa [hrhs] at hsum_le
  have hvar_le : Var[Z; μ] ≤ 0.03 * (μ[Z]) ^ 2 := by
    rw [hEZ]; nlinarith
  have hEZ_pos : 0 < μ[Z] := by linarith
  have hsub : {ω | Z ω < T} ⊆ {ω | μ[Z] / 2 ≤ |Z ω - μ[Z]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_of_neg (by linarith)]
    linarith
  have hmono := measureReal_mono hsub (measure_ne_top μ _)
  have hcheb_enn := meas_ge_le_variance_div_sq hmemLp_Z (c := μ[Z] / 2) (by positivity)
  have hcheb : μ.real {ω | μ[Z] / 2 ≤ |Z ω - μ[Z]|} ≤ Var[Z; μ] / (μ[Z] / 2) ^ 2 := by
    rw [measureReal_def]
    have hnn : 0 ≤ Var[Z; μ] / (μ[Z] / 2) ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    calc (μ {ω | μ[Z] / 2 ≤ |Z ω - μ[Z]|}).toReal
        ≤ (ENNReal.ofReal (Var[Z; μ] / (μ[Z] / 2) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn
      _ = Var[Z; μ] / (μ[Z] / 2) ^ 2 := ENNReal.toReal_ofReal hnn
  have hbound : Var[Z; μ] / (μ[Z] / 2) ^ 2 < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact (hmono.trans hcheb).trans_lt hbound

/-! ### Section 4 main results -/

/-- Probabilistic construction of a large equinumerous incidence-free pair in a finite symmetric
incidence structure of type `(v, k, lam)`: whenever `lam ≤ k / (64 * log k)`, there exist finite
subsets `X ⊆ P` and `Y ⊆ L` forming an equinumerous incidence-free pair with
`k * log k / (2 * lam) ≤ X.card`. -/
theorem exists_equinumerous_incidenceFree_of_le_div_log
    {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {v k lam : ℕ} [Configuration.IsSymmetricIncidenceType P L v k lam]
    (hlam : (lam : ℝ) ≤ (k : ℝ) / (64 * Real.log (k : ℝ))) :
    ∃ (X : Finset P) (Y : Finset L),
      Configuration.IsEquinumerousIncidenceFree X Y ∧
      (k : ℝ) * Real.log (k : ℝ) / (2 * (lam : ℝ)) ≤ (X.card : ℝ) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  -- Structural parameters of the symmetric incidence structure
  have hlam1 : 1 ≤ lam :=
    Configuration.IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
  have hcardP : Fintype.card P = v := by
    rw [← Nat.card_eq_fintype_card]
    exact Configuration.IsIncidenceType.card_points (P := P) (L := L) (v := v) (b := v) (k := k)
      (r := k) (lam := lam)
  have hcardL : Fintype.card L = v := by
    rw [← Nat.card_eq_fintype_card]
    exact Configuration.IsIncidenceType.card_lines (P := P) (L := L) (v := v) (b := v) (k := k)
      (r := k) (lam := lam)
  have ht : Configuration.IsTactical P L k k :=
    Configuration.IsIncidenceType.isTactical (v := v) (b := v) (lam := lam)
  have hcount : k * (k - 1) ≤ (v - 1) * lam :=
    Configuration.IsIncidenceType.r_mul_pred_le (P := P) (L := L) (v := v) (b := v) (k := k)
      (r := k) (lam := lam)
  -- Analytic parameter bounds
  obtain ⟨hk355, hlog_ge⟩ := k_ge_355_and_log_ge hlam1 hlam
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hv_lower := hv_lower_of_sis hk355 hlam1 hcount
  have hlam_log_div_k : (lam : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤ 1 / 64 := by
    have h1 : (lam : ℝ) * (64 * Real.log (k : ℝ)) ≤ (k : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hlam
    rw [div_le_iff₀ hk_pos]; linarith
  have hlog_div_k : Real.log (k : ℝ) / (k : ℝ) ≤ 1 / 64 := by
    have hlam1_real : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
    have h1 : Real.log (k : ℝ) / (k : ℝ) ≤ (lam : ℝ) * Real.log (k : ℝ) / (k : ℝ) := by
      gcongr; exact le_mul_of_one_le_left hlog_pos.le hlam1_real
    exact h1.trans hlam_log_div_k
  -- Sampling probability `p = (3 / 5) * log k / k` and threshold `T = k * log k / (2 * lam)`
  set pVal : ℝ := (3 / 5 : ℝ) * Real.log (k : ℝ) / (k : ℝ)
  have hp_pos : 0 < pVal := by dsimp only [pVal]; positivity
  have hp_le : pVal ≤ 3 / 320 := by
    have : pVal = (3 / 5 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) := by dsimp only [pVal]; ring
    linarith
  have h1p_ge : (317 / 320 : ℝ) ≤ 1 - pVal := by linarith
  let p : unitInterval := ⟨pVal, hp_pos.le, by linarith⟩
  have hp_coe : (p : ℝ) = pVal := rfl
  set T : ℝ := (k : ℝ) * Real.log (k : ℝ) / (2 * (lam : ℝ))
  -- Lower-tail Chernoff bound for `|X|`
  have hEX_ge : (0.598 : ℝ) * ((k : ℝ) * Real.log (k : ℝ) / (lam : ℝ)) ≤ (p : ℝ) * (v : ℝ) := by
    rw [hp_coe]
    have h1 := mul_le_mul_of_nonneg_left hv_lower hp_pos.le
    have h2 : pVal * ((354 / 355 : ℝ) * ((k : ℝ) ^ 2 / (lam : ℝ))) =
        (3 / 5 * (354 / 355) : ℝ) * ((k : ℝ) * Real.log (k : ℝ) / (lam : ℝ)) := by
      dsimp only [pVal]; field_simp [hk_pos.ne', hlam_pos.ne']
    have hkl : 0 ≤ (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) := by positivity
    nlinarith
  have hT_le_EX : T ≤ (1 - (1 / 10 : ℝ)) * ((p : ℝ) * (v : ℝ)) := by
    have hT_eq : T = (1 / 2 : ℝ) * ((k : ℝ) * Real.log (k : ℝ) / (lam : ℝ)) := by
      dsimp only [T]; ring
    have hkl : 0 ≤ (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) := by positivity
    rw [hT_eq]
    calc (1 / 2 : ℝ) * ((k : ℝ) * Real.log (k : ℝ) / (lam : ℝ))
        ≤ (9 / 10 : ℝ) * (0.598 * ((k : ℝ) * Real.log (k : ℝ) / (lam : ℝ))) := by nlinarith
      _ ≤ (9 / 10 : ℝ) * ((p : ℝ) * (v : ℝ)) := by nlinarith
      _ = (1 - (1 / 10 : ℝ)) * ((p : ℝ) * (v : ℝ)) := by ring
  have hEX_big : (1000 : ℝ) ≤ (p : ℝ) * (v : ℝ) := by
    have h1 : (lam : ℝ) * (64 * Real.log (k : ℝ)) ≤ (k : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hlam
    have hkl_ge : (64 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) := by
      rw [le_div_iff₀ hlam_pos]; nlinarith
    have hsq : (30 : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hProbX : (pointProd P p).real {ω : P → ℕ | ((∑ x : P, ω x : ℕ) : ℝ) < T} < 1 / 4 :=
    chernoff_sumX_lt_quarter p hcardP hT_le_EX hEX_big
  -- Second-moment Chebyshev bound for `|Y|`
  let ptsOf : L → Finset P := fun l ↦ Finset.univ.filter (· ∈ l)
  have hcard_ptsOf : ∀ l : L, (ptsOf l).card = k := fun l ↦ by
    dsimp only [ptsOf]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Configuration.pointCount]
    exact ht.pointCount_eq l
  let evB : L → Set (P → ℕ) := fun l ↦ zeroOnEvent (ptsOf l)
  have hmeas_evB : ∀ l : L, MeasurableSet (evB l) := fun l ↦ measurableSet_zeroOnEvent (ptsOf l)
  have hprob_evB : ∀ l : L, (pointProd P p).real (evB l) = (1 - pVal) ^ k := fun l ↦ by
    dsimp only [evB]; rw [measureReal_zeroOnEvent, hcard_ptsOf l, hp_coe]
  obtain ⟨hEY_ge_2T, hEY_big⟩ := expected_Y_bounds hk355 hlog_ge hlam1 hlam hv_lower rfl h1p_ge
  have hlam_p : (lam : ℝ) * pVal ≤ 3 / 320 := by
    have : (lam : ℝ) * pVal = (3 / 5 : ℝ) * ((lam : ℝ) * Real.log (k : ℝ) / (k : ℝ)) := by
      dsimp only [pVal]; ring
    linarith
  have hinv_lam : ((1 - (p : ℝ)) ^ lam)⁻¹ ≤ 1.02 := inv_one_sub_pow_lam_le hp_pos h1p_ge hlam_p
  have hlam_le_2k : lam ≤ 2 * k := by
    have h1 : (lam : ℝ) * (64 * Real.log (k : ℝ)) ≤ (k : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hlam
    have hle_real : (lam : ℝ) ≤ (k : ℝ) :=
      (le_mul_of_one_le_right hlam_pos.le (by linarith)).trans h1
    have : lam ≤ k := by exact_mod_cast hle_real
    omega
  have hcov_ne : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ →
      cov[(evB l₁).indicator (1 : (P → ℕ) → ℝ),
        (evB l₂).indicator (1 : (P → ℕ) → ℝ); pointProd P p] ≤
        0.02 * ((1 - pVal) ^ k * (1 - pVal) ^ k) := fun {l₁ l₂} hne ↦ by
    have hinter_le : (ptsOf l₁ ∩ ptsOf l₂).card ≤ lam := by
      have heq_inter : ptsOf l₁ ∩ ptsOf l₂ = Finset.univ.filter fun x : P ↦ x ∈ l₁ ∧ x ∈ l₂ := by
        ext x; simp only [ptsOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq_inter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        ← Configuration.blockInterCount_def]
      exact Configuration.IsSymmetricIncidenceType.blockInterCount_le (v := v) (k := k) hne
    exact cov_zeroOnEvent_le p (hcard_ptsOf l₁) (hcard_ptsOf l₂) hinter_le hlam_le_2k
      (by linarith) hinv_lam
  have hProbY : (pointProd P p).real
      {ω : P → ℕ | ∑ l : L, (evB l).indicator (1 : (P → ℕ) → ℝ) ω < T} < 1 / 4 := by
    refine chebyshev_sum_indicator_lt_quarter hmeas_evB hprob_evB ?_ ?_ hcov_ne
    · rw [hcardL]; have h2T : 2 * T = (k : ℝ) * Real.log (k : ℝ) / (lam : ℝ) := by
        dsimp only [T]; ring
      linarith
    · rw [hcardL]; exact hEY_big
  -- Union bound produces a `{0, 1}`-valued outcome `ω` with `|X(ω)| ≥ T` and `|Y(ω)| ≥ T`
  let badDeg : Set (P → ℕ) := {ω : P → ℕ | ∃ x : P, 1 < ω x}
  have hProbDeg : (pointProd P p).real badDeg = 0 := measureReal_badDeg_eq_zero p
  let badAll : Set (P → ℕ) :=
    ({ω : P → ℕ | ((∑ x : P, ω x : ℕ) : ℝ) < T} ∪
      {ω : P → ℕ | ∑ l : L, (evB l).indicator (1 : (P → ℕ) → ℝ) ω < T}) ∪ badDeg
  have hUnion : (pointProd P p).real badAll < 1 := by
    have hle1 := measureReal_union_le (μ := pointProd P p)
      ({ω : P → ℕ | ((∑ x : P, ω x : ℕ) : ℝ) < T} ∪
        {ω : P → ℕ | ∑ l : L, (evB l).indicator (1 : (P → ℕ) → ℝ) ω < T}) badDeg
    have hle2 := measureReal_union_le (μ := pointProd P p)
      {ω : P → ℕ | ((∑ x : P, ω x : ℕ) : ℝ) < T}
      {ω : P → ℕ | ∑ l : L, (evB l).indicator (1 : (P → ℕ) → ℝ) ω < T}
    linarith
  have hGood_nonempty : badAllᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty, probReal_univ] at hUnion
    exact lt_irrefl 1 hUnion
  obtain ⟨ω, hω⟩ := hGood_nonempty
  simp only [badAll, badDeg, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
    not_or, not_lt, not_exists] at hω
  obtain ⟨⟨hX_ge, hY_ge⟩, hle1⟩ := hω
  -- Construct incidence-free `(X₀, Y₀)` and shrink to equal cardinality `min X₀.card Y₀.card`
  let X₀ : Finset P := Finset.univ.filter fun x : P ↦ ω x = 1
  let Y₀ : Finset L := Finset.univ.filter fun l : L ↦ ω ∈ evB l
  have hcardX₀ : X₀.card = ∑ x : P, ω x := by
    dsimp only [X₀]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : ω x ≤ 1 := hle1 x
    split_ifs <;> omega
  have hcardY₀ : (Y₀.card : ℝ) = ∑ l : L, (evB l).indicator (1 : (P → ℕ) → ℝ) ω := by
    dsimp only [Y₀]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : ω ∈ evB l <;> simp [hl]
  have hIF₀ : Configuration.IsIncidenceFree P L (X₀ : Set P) (Y₀ : Set L) := by
    intro x hx l hl hxl
    have hx1 : ω x = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hl0 : ω ∈ evB l := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
    have hx0 : ω x = 0 := hl0 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxl⟩)
    omega
  set m : ℕ := min X₀.card Y₀.card
  obtain ⟨X, hXX₀, hXcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_left X₀.card Y₀.card)
  obtain ⟨Y, hYY₀, hYcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right X₀.card Y₀.card)
  refine ⟨X, Y, ⟨hIF₀.mono (Finset.coe_subset.mpr hXX₀) (Finset.coe_subset.mpr hYY₀),
    hXcard.trans hYcard.symm⟩, ?_⟩
  rw [hXcard]
  have hm_ge : T ≤ (m : ℝ) := by
    dsimp only [m]
    rw [Nat.cast_min]
    exact le_min (by rwa [hcardX₀]) (by rwa [hcardY₀])
  exact hm_ge

/-- Every finite polarity coclique `C` for a correlation `ρ` yields an equinumerous
incidence-free pair `(C, ρ(C))` of size `C.card`. -/
theorem isEquinumerousIncidenceFree_of_polarity_coclique
    {P L : Type*} [Membership P L] [DecidableEq L]
    {ρ : Configuration.Iso P L (Configuration.Dual L) (Configuration.Dual P)}
    {C : Finset P} (hC : Configuration.IsPolarityCoclique ρ (C : Set P)) :
    Configuration.IsEquinumerousIncidenceFree C
      (C.image fun p ↦ Configuration.Dual.ofDual (ρ.pointEquiv p)) :=
  Configuration.isEquinumerousIncidenceFree_of_isPolarityCoclique hC

end Papers.arxiv_2211_14339
