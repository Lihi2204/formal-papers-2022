module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2206_04549.GaussianStability
public import Papers.arxiv_2206_04549.SolveProgram

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Partial Coloring Step, Grid Quantization, and Operation Budget (`thm:partial-coloring`)

This module builds the algorithmic components, quantized Gaussian/scale threshold measure,
heavy/light column partitioning, and arithmetic operation budget for Theorem 2.2
(`thm:partial-coloring`) of `arXiv:2206.04549v1`:

1. **Gaussian LP parameters and threshold (`partialUnifMeasure`, `partialColoringThreshold`,
   `partialColoringThreshold_spec`)**: extracts the absolute constants
   $C_{\mathrm{gp}}, \eta_{\mathrm{gp}}, c_{\mathrm{gp}}$ from `gaussProgram_spec` and establishes
   the cutoff $N_{\mathrm{pc}} \ge 100$ above which all union tails are $\le 1/100$.
2. **Quantization and column splitting (`lightZeroPadMatrix`, `heavyZeroPadMatrix`,
   `lpMax_rescaled_quant_ge`)**: quantizes $(g, C_{\mathrm{Alg}})$ onto an integer grid of step
   $(16 n^4)^{-1}$ so the resulting Markov kernel factors through a countable space, zero-pads
   heavy columns $\mathcal{C}_{\mathrm{Heavy}}$ while preserving matrix dimensions, and proves
   quantitative LP stability under quantization and rescaling.
3. **Partial coloring kernel and budget (`partialColoring`, `partialColoringOps`,
   `partialColoringOps_le`)**: constructs the Borel probability measure `partialColoring A Λ` and
   establishes its $\tilde{O}(\mathrm{nnz}(A) + n^2)$ arithmetic operation budget across all
   dimensions $m, n \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2206_04549.partialUnifMeasure`: uniform probability measure on
  $[C_{\mathrm{gp}}, 2 C_{\mathrm{gp}}]$.
- `Papers.arxiv_2206_04549.partialColoringThreshold`: explicit large-$n$ threshold
  $N_{\mathrm{pc}} \ge 100$.
- `Papers.arxiv_2206_04549.lightZeroPadMatrix`,
  `Papers.arxiv_2206_04549.heavyZeroPadMatrix`: heavy/light column-zeroing decomposition.
- `Papers.arxiv_2206_04549.partialColoring`,
  `Papers.arxiv_2206_04549.instIsProbabilityMeasurePartialColoring`: Borel probability measure
  for Theorem 2.2 (`thm:partial-coloring`).
- `Papers.arxiv_2206_04549.partialColoringOps`,
  `Papers.arxiv_2206_04549.partialColoringOps_le`: $\tilde{O}(\mathrm{nnz}(A) + n^2)$
  operation budget.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`), Section 2:
Theorem 2.2 (`thm:partial-coloring`, lines 240--251 and proof setup at lines 291--307).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Extracted Gaussian Stability Parameters and Threshold -/

section PartialParameters

private lemma exists_pcParams :
    ∃ p : ℝ × ℝ × ℝ, 1 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), maxEntryNorm A ≤ 1 →
        (1 - 2 * Real.exp (-p.2.2 * (n : ℝ)) ≤
          (Discrepancy.gaussianPiFin n).real {g | vecL2Norm g ≤ 2 * √(n : ℝ)}) ∧
        (let ε : ℝ := 1 / Real.log (n : ℝ)
         4 / 5 ≤ ((Discrepancy.gaussianPiFin n).prod
           (ENNReal.ofReal p.1⁻¹ •
             MeasureTheory.volume.restrict (Set.Icc p.1 (2 * p.1)))).real
           {q : (Fin n → ℝ) × ℝ |
             ∀ x ∈ Discrepancy.spencerBody A q.2,
               dotProd q.1 x / √(n : ℝ) ≥
                 lpMax A q.2 q.1 / √(n : ℝ) - ε * p.2.1 * √(n : ℝ) →
               ((Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|).card : ℝ) ≥
                 p.2.1 * (n : ℝ)}) := by
  obtain ⟨C_gp, η_gp, c_gp, h1, h2, h3, h4⟩ := gaussProgram_spec
  exact ⟨(C_gp, η_gp, c_gp), h1, h2, h3, h4⟩

/-- Extracted scale constant $C_{\mathrm{gp}} \ge 1$ from `gaussProgram_spec`. -/
noncomputable def pcCgp : ℝ := exists_pcParams.choose.1

/-- Extracted coordinate fraction constant $\eta_{\mathrm{gp}} > 0$ from `gaussProgram_spec`. -/
noncomputable def pcEta : ℝ := exists_pcParams.choose.2.1

/-- Extracted Gaussian tail exponent $c_{\mathrm{gp}} > 0$ from `gaussProgram_spec`. -/
noncomputable def pcCexp : ℝ := exists_pcParams.choose.2.2

/-- Lower bound `1 ≤ pcCgp`. -/
lemma pcCgp_ge_one : 1 ≤ pcCgp := exists_pcParams.choose_spec.1

/-- Strict positivity `0 < pcCgp`. -/
lemma pcCgp_pos : 0 < pcCgp := lt_of_lt_of_le zero_lt_one pcCgp_ge_one

/-- Strict positivity `0 < pcEta`. -/
lemma pcEta_pos : 0 < pcEta := exists_pcParams.choose_spec.2.1

/-- Strict positivity `0 < pcCexp`. -/
lemma pcCexp_pos : 0 < pcCexp := exists_pcParams.choose_spec.2.2.1

/-- Instantiated `gaussProgram_spec` guarantee at `pcCgp`, `pcEta`, `pcCexp`. -/
theorem pcGauss_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) :
    (1 - 2 * Real.exp (-pcCexp * (n : ℝ)) ≤
      (Discrepancy.gaussianPiFin n).real {g | vecL2Norm g ≤ 2 * √(n : ℝ)}) ∧
    (let ε : ℝ := 1 / Real.log (n : ℝ)
     4 / 5 ≤ ((Discrepancy.gaussianPiFin n).prod
       (ENNReal.ofReal pcCgp⁻¹ •
         MeasureTheory.volume.restrict (Set.Icc pcCgp (2 * pcCgp)))).real
       {q : (Fin n → ℝ) × ℝ |
         ∀ x ∈ Discrepancy.spencerBody A q.2,
           dotProd q.1 x / √(n : ℝ) ≥
             lpMax A q.2 q.1 / √(n : ℝ) - ε * pcEta * √(n : ℝ) →
           ((Finset.univ.filter fun j : Fin n ↦ 1 - ε ≤ |x j|).card : ℝ) ≥
             pcEta * (n : ℝ)}) :=
  exists_pcParams.choose_spec.2.2.2 A hA

/-- Uniform probability distribution on $[C_{\mathrm{gp}}, 2 C_{\mathrm{gp}}]$. -/
@[expose] noncomputable def partialUnifMeasure : Measure ℝ :=
  ENNReal.ofReal pcCgp⁻¹ • MeasureTheory.volume.restrict (Set.Icc pcCgp (2 * pcCgp))

/-- Definitional formula for `partialUnifMeasure`. -/
lemma partialUnifMeasure_def :
    partialUnifMeasure =
      ENNReal.ofReal pcCgp⁻¹ • MeasureTheory.volume.restrict (Set.Icc pcCgp (2 * pcCgp)) := by
  rfl

/-- `partialUnifMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePartialUnif : IsProbabilityMeasure partialUnifMeasure := ⟨by
  have hC : 0 < pcCgp := pcCgp_pos
  rw [partialUnifMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le),
    show 2 * pcCgp - pcCgp = pcCgp by ring, inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one]⟩

private lemma exp_neg_nat_mul_log_eq_inv_pow {n : ℝ} (hn : 0 < n) (k : ℕ) :
    Real.exp (-(k : ℝ) * Real.log n) = (n ^ k)⁻¹ := by
  rw [show -(k : ℝ) * Real.log n = Real.log n * -(k : ℝ) by ring,
    ← Real.rpow_def_of_pos hn, Real.rpow_neg hn.le, Real.rpow_natCast]

private lemma two_mul_sq_mul_exp_neg_nat_log_anti {N n : ℕ} (hN : 0 < N) (hNn : N ≤ n)
    {k : ℕ} (hk : 2 ≤ k) :
    2 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * Real.log (n : ℝ)) ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-(k : ℝ) * Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN_pos hNn_r
  have hid : ∀ x : ℝ, 0 < x → x ^ 2 * (x ^ k)⁻¹ = (x ^ (k - 2))⁻¹ := fun x hx ↦ by
    have hk_eq : x ^ k = x ^ 2 * x ^ (k - 2) := by rw [← pow_add]; congr 1; omega
    rw [hk_eq]; field_simp [hx.ne']
  rw [exp_neg_nat_mul_log_eq_inv_pow hn_pos k, exp_neg_nat_mul_log_eq_inv_pow hN_pos k,
    mul_assoc 2 ((n : ℝ) ^ 2), hid (n : ℝ) hn_pos,
    mul_assoc 2 ((N : ℝ) ^ 2), hid (N : ℝ) hN_pos]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hN_pos.le hNn_r (k - 2))) zero_le_two

private lemma exists_partialColoringThreshold :
    ∃ N : ℕ, 100 ≤ N ∧
      2 * Real.exp (-pcCexp * (N : ℝ)) ≤ 1 / 100 ∧
      2 * (N : ℝ) ^ 2 * Real.exp (-(8 : ℕ) * Real.log (N : ℝ)) ≤ 1 / 100 ∧
      2 * (N : ℝ) ^ 2 * Real.exp (-(32 : ℕ) * Real.log (N : ℝ)) ≤ 1 / 100 ∧
      (100 : ℝ) ≤ Real.log (N : ℝ) ∧
      2 * pcCgp ≤ √(Real.log (N : ℝ)) / 3 ∧
      1 / Real.log (N : ℝ) ≤ min (1 / 8 : ℝ) (pcEta / 8) ∧
      (∀ n : ℕ, N ≤ n → 32 * Real.log (n : ℝ) ≤ √(n : ℝ)) := by
  have hc_pos : 0 < pcCexp := pcCexp_pos
  have heta_pos : 0 < pcEta := pcEta_pos
  have hcgp_pos : 0 < pcCgp := pcCgp_pos
  have hL : ∃ L : ℝ, 100 ≤ L ∧
      Real.exp (36 * pcCgp ^ 2 + 8 / pcEta + 100) ≤ L ∧
      (200 : ℝ) * Real.exp (-pcCexp * L) ≤ 1 ∧
      (200 : ℝ) ≤ L ^ 6 ∧
      ∀ n : ℕ, L ≤ (n : ℝ) → 32 * Real.log (n : ℝ) ≤ √(n : ℝ) := by
    have ht1 : Tendsto (fun x : ℝ ↦ 200 * Real.exp (-pcCexp * x)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))).const_mul 200
    obtain ⟨M1, hM1⟩ := eventually_atTop.mp
      (ht1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))
    let M2 : ℝ := 128 ^ 4
    let L : ℝ := max 100 (max (Real.exp (36 * pcCgp ^ 2 + 8 / pcEta + 100)) (max M1 M2))
    have hL100 : 100 ≤ L := le_max_left _ _
    have hLexp : Real.exp (36 * pcCgp ^ 2 + 8 / pcEta + 100) ≤ L :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hLM1 : M1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hLM2 : M2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    refine ⟨L, hL100, hLexp, hM1 L hLM1, ?_, fun n hn ↦ ?_⟩
    · have h1 : (200 : ℝ) ≤ 100 ^ 2 := by norm_num
      have hL2 : (100 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL100 2
      have hL6 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hn_ge : M2 ≤ (n : ℝ) := hLM2.trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by dsimp [M2]; positivity) hn_ge
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hq_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
      have hq_ge : (128 : ℝ) ≤ √(√(n : ℝ)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 128)]
        refine Real.sqrt_le_sqrt ?_
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 128 ^ 2)]
        exact Real.sqrt_le_sqrt (by linarith [show (128 ^ 2 : ℝ) ^ 2 = M2 by norm_num [M2]])
      have hn_r4 : √(√(n : ℝ)) ^ 4 = (n : ℝ) := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt hn_pos.le]
      have hlog4 : Real.log (n : ℝ) = 4 * Real.log (√(√(n : ℝ))) := by
        conv_lhs => rw [← hn_r4, Real.log_pow]; norm_num
      have hlog_sub := Real.log_le_sub_one_of_pos hq_pos
      have hmul : 128 * √(√(n : ℝ)) ≤ √(n : ℝ) := by nlinarith [Real.sq_sqrt hsq_pos.le]
      linarith
  obtain ⟨L, hL100, hLexp, hLex1, hLpow6, hLtail⟩ := hL
  let N : ℕ := Nat.ceil L
  have hN_ge : L ≤ (N : ℝ) := Nat.le_ceil L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n hn ↦ hLtail n (hN_ge.trans (by exact_mod_cast hn))⟩
  · rw [← Nat.cast_le (α := ℝ)]; exact hL100.trans hN_ge
  · have hmul : -pcCexp * (N : ℝ) ≤ -pcCexp * L := by nlinarith
    linarith [Real.exp_le_exp.mpr hmul]
  · rw [exp_neg_nat_mul_log_eq_inv_pow hN_pos 8]
    have hpow6 : (200 : ℝ) ≤ (N : ℝ) ^ 6 := hLpow6.trans (pow_le_pow_left₀ (by linarith) hN_ge 6)
    have hpow_id : (N : ℝ) ^ 2 * ((N : ℝ) ^ 8)⁻¹ = ((N : ℝ) ^ 6)⁻¹ := by
      rw [show (N : ℝ) ^ 8 = (N : ℝ) ^ 2 * (N : ℝ) ^ 6 by ring]; field_simp [hN_pos.ne']
    rw [mul_assoc, hpow_id, mul_inv_le_iff₀ (by positivity)]
    linarith
  · rw [exp_neg_nat_mul_log_eq_inv_pow hN_pos 32]
    have hpow6 : (200 : ℝ) ≤ (N : ℝ) ^ 6 := hLpow6.trans (pow_le_pow_left₀ (by linarith) hN_ge 6)
    have hpow24 : (1 : ℝ) ≤ (N : ℝ) ^ 24 := one_le_pow₀ (by linarith)
    have hpow_id : (N : ℝ) ^ 2 * ((N : ℝ) ^ 32)⁻¹ = ((N : ℝ) ^ 30)⁻¹ := by
      rw [show (N : ℝ) ^ 32 = (N : ℝ) ^ 2 * (N : ℝ) ^ 30 by ring]; field_simp [hN_pos.ne']
    have h30 : (N : ℝ) ^ 30 = (N : ℝ) ^ 6 * (N : ℝ) ^ 24 := by ring
    rw [mul_assoc, hpow_id, mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : (100 : ℝ) ≤ 36 * pcCgp ^ 2 + 8 / pcEta + 100 := by
      linarith [show 0 ≤ 36 * pcCgp ^ 2 + 8 / pcEta by positivity]
    exact (Real.le_log_iff_exp_le hN_pos).mpr ((Real.exp_le_exp.mpr h1).trans (hLexp.trans hN_ge))
  · have h1 : 36 * pcCgp ^ 2 ≤ 36 * pcCgp ^ 2 + 8 / pcEta + 100 := by
      linarith [show 0 ≤ 8 / pcEta + 100 by positivity]
    have hlog : (6 * pcCgp) ^ 2 ≤ Real.log (N : ℝ) := by
      rw [show (6 * pcCgp) ^ 2 = 36 * pcCgp ^ 2 by ring]
      exact (Real.le_log_iff_exp_le hN_pos).mpr ((Real.exp_le_exp.mpr h1).trans (hLexp.trans hN_ge))
    have hsq : 6 * pcCgp ≤ √(Real.log (N : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * pcCgp)]
      exact Real.sqrt_le_sqrt hlog
    linarith
  · have h1 : 8 / pcEta + 8 ≤ 36 * pcCgp ^ 2 + 8 / pcEta + 100 := by
      linarith [show 0 ≤ 36 * pcCgp ^ 2 by positivity]
    have hlog : 8 / pcEta + 8 ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le hN_pos).mpr ((Real.exp_le_exp.mpr h1).trans (hLexp.trans hN_ge))
    have hlog_pos : 0 < Real.log (N : ℝ) := by
      linarith [div_pos (by norm_num : (0 : ℝ) < 8) heta_pos]
    rw [le_min_iff, div_le_iff₀ hlog_pos, div_le_iff₀ hlog_pos]
    refine ⟨by linarith [div_pos (by norm_num : (0 : ℝ) < 8) heta_pos], ?_⟩
    have hmul8 : (1 : ℝ) = (pcEta / 8) * (8 / pcEta) := by field_simp [heta_pos.ne']
    calc (1 : ℝ) = (pcEta / 8) * (8 / pcEta) := hmul8
      _ ≤ (pcEta / 8) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Cutoff $N_{\mathrm{pc}} \ge 100$ above which `gaussProgram_spec` parameters satisfy
$2 C_{\mathrm{gp}} \le \sqrt{\log n}/3$, $1/\log n \le \min(1/8, \eta_{\mathrm{gp}}/8)$, and all
finite-sample union tails are at most $1/100$. -/
noncomputable def partialColoringThreshold : ℕ :=
  exists_partialColoringThreshold.choose

/-- Asymptotic tail and parameter inequalities valid for all `partialColoringThreshold ≤ n`. -/
theorem partialColoringThreshold_spec :
    100 ≤ partialColoringThreshold ∧
      2 * pcCgp ≤ √(Real.log (partialColoringThreshold : ℝ)) / 3 ∧
      1 / Real.log (partialColoringThreshold : ℝ) ≤ min (1 / 8 : ℝ) (pcEta / 8) ∧
      ∀ n : ℕ, partialColoringThreshold ≤ n →
        2 * Real.exp (-pcCexp * (n : ℝ)) ≤ 1 / 100 ∧
        2 * (n : ℝ) ^ 2 * Real.exp (-(16 : ℝ) * Real.log (n : ℝ) / 2) ≤ 1 / 100 ∧
        2 * (n : ℝ) ^ 2 * Real.exp (-(32 : ℝ) * Real.log (n : ℝ)) ≤ 1 / 100 ∧
        (100 : ℝ) ≤ Real.log (n : ℝ) ∧
        2 * pcCgp ≤ √(Real.log (n : ℝ)) / 3 ∧
        1 / Real.log (n : ℝ) ≤ min (1 / 8 : ℝ) (pcEta / 8) ∧
        32 * Real.log (n : ℝ) ≤ √(n : ℝ) := by
  obtain ⟨h100, hcexp, hexp8, hexp32, hlog100, hc3, heta, hsqrt_log⟩ :=
    exists_partialColoringThreshold.choose_spec
  rw [show exists_partialColoringThreshold.choose = partialColoringThreshold from rfl]
    at h100 hcexp hexp8 hexp32 hlog100 hc3 heta hsqrt_log
  have hN_pos_nat : 0 < partialColoringThreshold := lt_of_lt_of_le (by norm_num) h100
  have hN_pos : (0 : ℝ) < (partialColoringThreshold : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  refine ⟨h100, hc3, heta, fun n hn ↦ ?_⟩
  have hn_cast : (partialColoringThreshold : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_mono : Real.log (partialColoringThreshold : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hN_pos hn_cast
  have hlogN_pos : 0 < Real.log (partialColoringThreshold : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, hlog100.trans hlog_mono, ?_, ?_, hsqrt_log n hn⟩
  · have h : -pcCexp * (n : ℝ) ≤ -pcCexp * (partialColoringThreshold : ℝ) := by
      nlinarith [pcCexp_pos]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) zero_le_two).trans hcexp
  · rw [show -(16 : ℝ) * Real.log (n : ℝ) / 2 = -((8 : ℕ) : ℝ) * Real.log (n : ℝ) by
      norm_num; ring]
    exact (two_mul_sq_mul_exp_neg_nat_log_anti hN_pos_nat hn (by norm_num)).trans hexp8
  · rw [show -(32 : ℝ) * Real.log (n : ℝ) = -((32 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num]
    exact (two_mul_sq_mul_exp_neg_nat_log_anti hN_pos_nat hn (by norm_num)).trans hexp32
  · exact hc3.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hlog_mono) (by norm_num))
  · exact (one_div_le_one_div_of_le hlogN_pos hlog_mono).trans heta

end PartialParameters

/-! ### Section 2: Lattice Quantization, Column Splitting, and Measurability -/

section QuantizationAndSplitting

/-- Grid resolution $(16 n^4)$ used to quantize Gaussian vectors and LP scales. -/
@[expose] def partialGridScale (n : ℕ) : ℝ := 16 * (n : ℝ) ^ 4

/-- Definitional formula for `partialGridScale`. -/
lemma partialGridScale_def (n : ℕ) : partialGridScale n = 16 * (n : ℝ) ^ 4 := by rfl

lemma partialGridScale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < partialGridScale n := by
  rw [partialGridScale_def]; positivity

/-- Quantize a real vector $g \in \mathbb{R}^n$ to integer lattice coordinates
$\lfloor g_j \cdot 16 n^4 \rfloor$. -/
@[expose] noncomputable def quantizeVec {n : ℕ} (g : Fin n → ℝ) : Fin n → ℤ :=
  fun j ↦ ⌊g j * partialGridScale n⌋

/-- Dequantize integer lattice coordinates $q \in \mathbb{Z}^n$ back to $\mathbb{R}^n$. -/
@[expose] noncomputable def dequantizeVec {n : ℕ} (q : Fin n → ℤ) : Fin n → ℝ :=
  fun j ↦ (q j : ℝ) / partialGridScale n

/-- Quantize a real LP scale parameter $C$ onto $(16 n^4)^{-1} \mathbb{Z}$. -/
@[expose] noncomputable def quantizeScale (n : ℕ) (C : ℝ) : ℤ :=
  ⌊C * partialGridScale n⌋

/-- Dequantize integer scale $q_C \in \mathbb{Z}$, clamped below at $C_{\mathrm{gp}}$. -/
@[expose] noncomputable def dequantizeScale (n : ℕ) (qC : ℤ) : ℝ :=
  max pcCgp ((qC : ℝ) / partialGridScale n)

/-- Pointwise evaluation of `quantizeVec`. -/
@[simp] lemma quantizeVec_apply {n : ℕ} (g : Fin n → ℝ) (j : Fin n) :
    quantizeVec g j = ⌊g j * partialGridScale n⌋ := by rfl

/-- Pointwise evaluation of `dequantizeVec`. -/
@[simp] lemma dequantizeVec_apply {n : ℕ} (q : Fin n → ℤ) (j : Fin n) :
    dequantizeVec q j = (q j : ℝ) / partialGridScale n := by rfl

/-- Evaluative formula for `quantizeScale`. -/
@[simp] lemma quantizeScale_apply (n : ℕ) (C : ℝ) :
    quantizeScale n C = ⌊C * partialGridScale n⌋ := by rfl

/-- Evaluative formula for `dequantizeScale`. -/
@[simp] lemma dequantizeScale_apply (n : ℕ) (qC : ℤ) :
    dequantizeScale n qC = max pcCgp ((qC : ℝ) / partialGridScale n) := by rfl

/-- Euclidean approximation error of `dequantizeVec (quantizeVec g)` is at most
$(16 n^3 \sqrt{n})^{-1}$. -/
theorem dequantizeVec_dist_le {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    vecL2Norm (fun j ↦ g j - dequantizeVec (quantizeVec g) j) ≤
      1 / (16 * (n : ℝ) ^ 3 * √(n : ℝ)) := by
  have hS_pos : 0 < partialGridScale n := by dsimp [partialGridScale]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcoord : ∀ j : Fin n, |g j - dequantizeVec (quantizeVec g) j| ≤ 1 / partialGridScale n := by
    intro j
    dsimp [dequantizeVec, quantizeVec]
    have h1 := Int.floor_le (g j * partialGridScale n)
    have h2 := Int.lt_floor_add_one (g j * partialGridScale n)
    have hdiff_nn : 0 ≤ g j - (⌊g j * partialGridScale n⌋ : ℝ) / partialGridScale n := by
      rw [sub_nonneg, div_le_iff₀ hS_pos]; exact h1
    have hdiff_lt : g j - (⌊g j * partialGridScale n⌋ : ℝ) / partialGridScale n ≤
        1 / partialGridScale n := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hS_pos]; linarith
    rw [abs_of_nonneg hdiff_nn]; exact hdiff_lt
  have hsq : vecL2NormSq (fun j ↦ g j - dequantizeVec (quantizeVec g) j) ≤
      (n : ℝ) * (1 / partialGridScale n) ^ 2 := by
    rw [vecL2NormSq_apply]
    calc ∑ j : Fin n, (g j - dequantizeVec (quantizeVec g) j) ^ 2
        ≤ ∑ _j : Fin n, (1 / partialGridScale n) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = (n : ℝ) * (1 / partialGridScale n) ^ 2 := by simp
  have hnorm := Real.sqrt_le_sqrt hsq
  rw [← vecL2Norm_def, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)] at hnorm
  refine hnorm.trans_eq ?_
  dsimp [partialGridScale]
  rw [show √(n : ℝ) * (1 / (16 * (n : ℝ) ^ 4)) =
    (√(n : ℝ) * √(n : ℝ)) / (16 * (n : ℝ) ^ 4 * √(n : ℝ)) by field_simp,
    Real.mul_self_sqrt hn_pos.le]
  field_simp

/-- Heavy-column zero-padded light matrix: zeroes columns in `heavyCols A T` so all columns
have at most `⌊T⌋₊` nonzeros while keeping dimensions `m × n`. -/
@[expose] noncomputable def lightZeroPadMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ∈ heavyCols A T then 0 else A i j

/-- Definitional formula for `lightZeroPadMatrix`. -/
lemma lightZeroPadMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    lightZeroPadMatrix A T = Matrix.of fun i j ↦ if j ∈ heavyCols A T then 0 else A i j := by
  rfl

/-- Uniform-sign heavy-column matrix: zeroes columns outside `heavyCols A T`. -/
@[expose] noncomputable def heavyZeroPadMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ∈ heavyCols A T then A i j else 0

/-- Definitional formula for `heavyZeroPadMatrix`. -/
lemma heavyZeroPadMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    heavyZeroPadMatrix A T = Matrix.of fun i j ↦ if j ∈ heavyCols A T then A i j else 0 := by
  rfl

/-- Matrix-vector split across heavy and light columns. -/
theorem matVec_split_heavy_light {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ)
    (v_h v_l : Fin n → ℝ) :
    matVec A (fun j ↦ if j ∈ heavyCols A T then v_h j else v_l j) =
      matVec (heavyZeroPadMatrix A T) v_h + matVec (lightZeroPadMatrix A T) v_l := by
  classical
  ext i; simp only [Pi.add_apply, matVec_apply, heavyZeroPadMatrix, lightZeroPadMatrix,
    Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ heavyCols A T <;> simp [hj]

/-- Zero-padding heavy columns does not increase `maxEntryNorm`. -/
theorem maxEntryNorm_lightZeroPad_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    maxEntryNorm (lightZeroPadMatrix A T) ≤ maxEntryNorm A := by
  rw [maxEntryNorm_le_iff _ (maxEntryNorm_nonneg A)]
  intro i j; dsimp [lightZeroPadMatrix]; split_ifs
  · simpa using maxEntryNorm_nonneg A
  · exact abs_apply_le_maxEntryNorm A i j

/-- Every column of `lightZeroPadMatrix A T` has at most `⌊T⌋₊` nonzeros. -/
theorem colNnz_lightZeroPad_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (T : ℝ) :
    colNnz (lightZeroPadMatrix A T) j ≤ Nat.floor T := by
  classical
  by_cases hj : j ∈ heavyCols A T
  · have hz : colNnz (lightZeroPadMatrix A T) j = 0 := by
      rw [colNnz_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      dsimp [lightZeroPadMatrix]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      exact not_not.mpr rfl
    rw [hz]; exact Nat.zero_le _
  · have hlt : (colNnz A j : ℝ) < T := by simpa [mem_heavyCols_iff] using hj
    have hsub : colNnz (lightZeroPadMatrix A T) j ≤ colNnz A j := by
      rw [colNnz_apply, colNnz_apply]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, lightZeroPadMatrix, Matrix.of_apply, hj, ↓reduceIte] at hi ⊢
      exact hi
    refine hsub.trans ?_
    by_contra! hgt
    have hle : (Nat.floor T + 1 : ℕ) ≤ colNnz A j := by omega
    have hle_r : (Nat.floor T : ℝ) + 1 ≤ (colNnz A j : ℝ) := by exact_mod_cast hle
    linarith [Nat.lt_floor_add_one T]

/-- When `maxEntryNorm A ≤ 1`, every row of `heavyZeroPadMatrix A T` has squared $\ell_2$ norm
at most `(heavyCols A T).card`. -/
theorem rowL2NormSq_heavyZeroPad_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) (T : ℝ) (i : Fin m) :
    rowL2NormSq (heavyZeroPadMatrix A T) i ≤ ((heavyCols A T).card : ℝ) := by
  rw [rowL2NormSq_apply]
  have h1 : ∑ j : Fin n, (heavyZeroPadMatrix A T i j) ^ 2 ≤
      ∑ j ∈ heavyCols A T, (1 : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ heavyCols A T)]
    have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ heavyCols A T),
        (heavyZeroPadMatrix A T i j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        dsimp [heavyZeroPadMatrix]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hj).2)]
        norm_num
    rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    simp only [heavyZeroPadMatrix, Matrix.of_apply, hj, ↓reduceIte]
    have hij := (abs_apply_le_maxEntryNorm A i j).trans hA
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hij 2
  simpa using h1

/-- Every vector $y \in \mathrm{spencerBody}\,A\,C$ has Euclidean norm at most $\sqrt{n}$. -/
theorem vecL2Norm_le_sqrt_spencerBody {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} {y : Fin n → ℝ}
    (hy : y ∈ Discrepancy.spencerBody A C) : vecL2Norm y ≤ √(n : ℝ) := by
  rw [Discrepancy.mem_spencerBody_iff] at hy
  exact (vecL2Norm_le_sqrt_mul_vecLinfNorm y).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) ((vecLinfNorm_le_iff y zero_le_one).mpr hy.1))

/-- Perturbation bound relating quantized/rescaled LP optimum `(C_q, g_s)` back to `(C, g)`. -/
theorem lpMax_rescaled_quant_ge {m n : ℕ} (hn : 100 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {C C_q : ℝ} (hC : 1 ≤ C) (_hC_hi : C ≤ 2 * pcCgp)
    (hCq_lb : C - 1 / partialGridScale n ≤ C_q) (hCq_le : C_q ≤ C)
    (g g_s : Fin n → ℝ) (hg : vecL2Norm g ≤ 2 * √(n : ℝ))
    (hdiff : vecL2Norm (fun j ↦ g j - g_s j) ≤ 1 / (2 * (n : ℝ))) :
    lpMax A C_q g_s / √(n : ℝ) - √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≥
      lpMax A C g / √(n : ℝ) - (2 / (Real.log (n : ℝ)) ^ 2) * √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hS_ge : (16 : ℝ) * 100 ^ 4 ≤ partialGridScale n := by
    dsimp [partialGridScale]
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    gcongr
  have hCq_ge1 : 1 - 1 / partialGridScale n ≤ C_q := by linarith
  have hCq_pos : 0 < C_q := by
    have hinv : 1 / partialGridScale n < 1 := by
      rw [div_lt_one (by dsimp [partialGridScale]; positivity)]
      linarith
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_spencerBody_dotProd_eq_lpMax A hC_pos.le g
  let α : ℝ := C_q / C
  have hα0 : 0 ≤ α := div_nonneg hCq_pos.le hC_pos.le
  have hα1 : α ≤ 1 := (div_le_one hC_pos).mpr hCq_le
  let y_s : Fin n → ℝ := fun j ↦ α * y j
  have hy_s_mem : y_s ∈ Discrepancy.spencerBody A C_q := by
    have hCq_eq : α * C = C_q := div_mul_cancel₀ _ hC_pos.ne'
    rw [← hCq_eq]
    exact spencerBody_smul_mem hy hα0 hα1
  have hlp_ge : dotProd g_s y_s ≤ lpMax A C_q g_s := le_lpMax_of_mem hy_s_mem
  have hdot_split : dotProd g_s y_s = α * dotProd g y - dotProd (fun j ↦ g j - g_s j) y_s := by
    simp only [dotProd_apply, y_s, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiff_dot : |dotProd (fun j ↦ g j - g_s j) y_s| ≤ 1 / (2 * √(n : ℝ)) := by
    have hys2 : vecL2Norm y_s ≤ √(n : ℝ) := vecL2Norm_le_sqrt_spencerBody hy_s_mem
    have h_eq : (1 / (2 * (n : ℝ))) * √(n : ℝ) = 1 / (2 * √(n : ℝ)) := by
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
      nlinarith [hsq]
    calc |dotProd (fun j ↦ g j - g_s j) y_s|
        ≤ vecL2Norm (fun j ↦ g j - g_s j) * vecL2Norm y_s := abs_dotProd_le_vecL2Norm _ _
      _ ≤ (1 / (2 * (n : ℝ))) * √(n : ℝ) :=
          mul_le_mul hdiff hys2 (vecL2Norm_nonneg _) (by positivity)
      _ = 1 / (2 * √(n : ℝ)) := h_eq
  have h1mα : 1 - α ≤ 1 / (partialGridScale n * C) := by
    rw [show 1 - α = (C - C_q) / C by dsimp [α]; field_simp [hC_pos.ne']]
    have hsub : C - C_q ≤ 1 / partialGridScale n := by linarith
    exact (div_le_div_of_nonneg_right hsub hC_pos.le).trans_eq (by ring)
  have hlp_ub : lpMax A C g ≤ 2 * (n : ℝ) := by
    rw [← hy_eq]
    exact (le_abs_self _).trans ((abs_dotProd_le_vecL2Norm g y).trans
      ((mul_le_mul hg (vecL2Norm_le_sqrt_spencerBody hy) (vecL2Norm_nonneg y)
        (by positivity)).trans_eq (by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le])))
  have hdrop : (1 - α) * lpMax A C g ≤ 2 / (16 * (n : ℝ) ^ 3) := by
    have h1 : (1 - α) * lpMax A C g ≤ (1 / (partialGridScale n * C)) * (2 * (n : ℝ)) :=
      mul_le_mul h1mα hlp_ub (lpMax_nonneg A hC_pos.le g) (by positivity)
    have h2 : (1 / (partialGridScale n * C)) * (2 * (n : ℝ)) ≤
        (1 / partialGridScale n) * (2 * (n : ℝ)) := by
      have hsc : partialGridScale n ≤ partialGridScale n * C :=
        le_mul_of_one_le_right (by dsimp [partialGridScale]; positivity) hC
      have hinv := one_div_le_one_div_of_le (by dsimp [partialGridScale]; positivity) hsc
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    refine h1.trans (h2.trans_eq ?_)
    dsimp [partialGridScale]; field_simp
  have herr_sum : (2 / (16 * (n : ℝ) ^ 3) + 1 / (2 * √(n : ℝ))) / √(n : ℝ) ≤
      √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hlog_le_n : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have hsq : Real.log (n : ℝ) ≤ √(n : ℝ) := by
        have hn_r4 : √(√(n : ℝ)) ^ 4 = (n : ℝ) := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt hn_pos.le]
        have hq : Real.log (n : ℝ) = 4 * Real.log (√(√(n : ℝ))) := by
          conv_lhs => rw [← hn_r4, Real.log_pow]; norm_num
        have hleq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hsq_pos)
        nlinarith [sq_nonneg (√(√(n : ℝ)) - 2), Real.sq_sqrt hsq_pos.le]
      calc (Real.log (n : ℝ)) ^ 2 ≤ (√(n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_pos.le hsq 2
        _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hcomb1 : (2 / (16 * (n : ℝ) ^ 3) + 1 / (2 * √(n : ℝ))) / √(n : ℝ) ≤ 1 / (n : ℝ) := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h_a : 2 / (16 * (n : ℝ) ^ 3) / √(n : ℝ) ≤ 1 / (2 * (n : ℝ)) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsqn : (1 : ℝ) ≤ √(n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hn2_ge : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc 2 * (2 * (n : ℝ)) = 4 * (n : ℝ) := by ring
          _ ≤ 16 * (n : ℝ) ^ 3 := by nlinarith
          _ = 1 * (16 * (n : ℝ) ^ 3 * 1) := by ring
          _ ≤ 1 * (16 * (n : ℝ) ^ 3 * √(n : ℝ)) := by gcongr
      have h_b : 1 / (2 * √(n : ℝ)) / √(n : ℝ) = 1 / (2 * (n : ℝ)) := by
        rw [div_div, mul_assoc, Real.mul_self_sqrt hn_pos.le]
      rw [add_div]
      linarith [show 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) by ring]
    have hcomb2 : 1 / (n : ℝ) ≤ 1 / (Real.log (n : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hlog_le_n
    have hsq_ge1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hcomb3 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right hsq_ge1 (by positivity)
    linarith
  have hmain : dotProd g_s y_s ≥ lpMax A C g - (2 / (16 * (n : ℝ) ^ 3) + 1 / (2 * √(n : ℝ))) := by
    have hd := (abs_le.mp hdiff_dot).2
    have h1 : α * dotProd g y = lpMax A C g - (1 - α) * lpMax A C g := by
      rw [hy_eq]; ring
    linarith
  have hdiv : lpMax A C g / √(n : ℝ) -
      (2 / (16 * (n : ℝ) ^ 3) + 1 / (2 * √(n : ℝ))) / √(n : ℝ) ≤
      lpMax A C_q g_s / √(n : ℝ) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (hmain.trans hlp_ge) hsq_pos.le
  have hmul : 2 / (Real.log (n : ℝ)) ^ 2 * √(n : ℝ) =
      √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 + √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
  linarith

/-- Measurability of the target event set for `partialColoring`. -/
theorem measurableSet_partialColoringTarget {m n : ℕ}
    (A' : Matrix (Fin m) (Fin n) ℝ) (C_pc : ℝ) (hC : 0 ≤ C_pc) :
    MeasurableSet
      {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
        (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
        vecLinfNorm (matVec A' v) ≤
          C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  have h1 : MeasurableSet {v : Fin n → ℝ | ∀ j, |v j| ≤ 1} := by
    rw [show {v : Fin n → ℝ | ∀ j, |v j| ≤ 1} = ⋂ j : Fin n, {v | |v j| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const).measurableSet
  have h2 : MeasurableSet {v : Fin n → ℝ |
      (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ)} := by
    have hmeas : Measurable fun v : Fin n → ℝ ↦
        ∑ j : Fin n, if v j = 1 ∨ v j = -1 then (1 : ℝ) else 0 := by
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
      exact ((measurable_pi_apply j) (measurableSet_singleton 1)).union
        ((measurable_pi_apply j) (measurableSet_singleton (-1)))
    have heq : {v : Fin n → ℝ |
        (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ)} =
        {v : Fin n → ℝ | (n : ℝ) / C_pc ≤
          ∑ j : Fin n, if v j = 1 ∨ v j = -1 then (1 : ℝ) else 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]
    exact hmeas measurableSet_Ici
  have hlog : 0 ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
    refine Real.log_nonneg ?_; linarith [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]
  let B : ℝ := C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))
  have hB : 0 ≤ B := by positivity
  have h3 : MeasurableSet {v : Fin n → ℝ | vecLinfNorm (matVec A' v) ≤ B} := by
    rw [show {v : Fin n → ℝ | vecLinfNorm (matVec A' v) ≤ B} =
        ⋂ i : Fin m, {v : Fin n → ℝ | |matVec A' v i| ≤ B} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter, vecLinfNorm_le_iff _ hB]]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hcont : Continuous fun v : Fin n → ℝ ↦ |matVec A' v i| := by
      simp only [matVec_apply]; fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have h_eq : {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
        (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
        vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} =
      ({v : Fin n → ℝ | ∀ j, |v j| ≤ 1} ∩
        {v : Fin n → ℝ | (n : ℝ) / C_pc ≤
          ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ)}) ∩
      {v : Fin n → ℝ | vecLinfNorm (matVec A' v) ≤ B} := by
    ext v; simp [B, and_assoc]
  rw [h_eq]; exact (h1.inter h2).inter h3

/-- Measurability of the lattice-quantized map `(g, C) ↦ (quantizeVec g, quantizeScale n C)`. -/
theorem measurable_quantizePair (n : ℕ) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ (quantizeVec p.1, quantizeScale n p.2) := by
  have hfloor : Measurable fun x : ℝ ↦ (⌊x⌋ : ℤ) :=
    measurable_to_countable' fun z ↦ by
      have hpre : ((fun x : ℝ ↦ (⌊x⌋ : ℤ)) ⁻¹' {z}) = Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
        ext x; simp
      rw [hpre]; exact measurableSet_Ico
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]
    intro j
    exact hfloor.comp (((measurable_pi_apply j).comp measurable_fst).mul_const _)
  · exact hfloor.comp (measurable_snd.mul_const _)

end QuantizationAndSplitting

/-! ### Section 3: Partial Coloring Algorithm and Operation Budget -/

section PartialAlgorithm

/-- Post-LP rounding and heavy-column uniform sign combination step. -/
noncomputable def roundCombineAlg {m n : ℕ} (A' : Matrix (Fin m) (Fin n) ℝ)
    (T_heavy : ℝ) (v₂' : Fin n → ℝ) : RandAlg (Fin n → ℝ) :=
  let H := heavyCols A' T_heavy
  let ε : ℝ := 1 / Real.log (n : ℝ)
  let T_round : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j ∉ H ∧ 1 - 2 * ε ≤ |v₂' j|
  (RandAlg.indepRoundSignVec v₂' T_round).bind fun v_l ↦
    (RandAlg.uniformSignVec n).map (fun v_h j ↦ if j ∈ H then v_h j else v_l j) (2 * n)

/-- Definitional formula for `roundCombineAlg`. -/
lemma roundCombineAlg_def {m n : ℕ} (A' : Matrix (Fin m) (Fin n) ℝ)
    (T_heavy : ℝ) (v₂' : Fin n → ℝ) :
    roundCombineAlg A' T_heavy v₂' =
      let H := heavyCols A' T_heavy
      let ε : ℝ := 1 / Real.log (n : ℝ)
      let T_round : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j ∉ H ∧ 1 - 2 * ε ≤ |v₂' j|
      (RandAlg.indepRoundSignVec v₂' T_round).bind fun v_l ↦
        (RandAlg.uniformSignVec n).map (fun v_h j ↦ if j ∈ H then v_h j else v_l j) (2 * n) := by
  rfl

/-- Worst-case operation count of `roundCombineAlg` is at most $8n$. -/
theorem roundCombineAlg_maxOps {m n : ℕ} (A' : Matrix (Fin m) (Fin n) ℝ)
    (T_heavy : ℝ) (v₂' : Fin n → ℝ) :
    (roundCombineAlg A' T_heavy v₂').maxOps ≤ 8 * n := by
  rw [roundCombineAlg_def]
  refine (RandAlg.bind_maxOps_le _ _ (4 * n) fun v_l _ ↦ ?_).trans ?_
  · rw [RandAlg.map_maxOps, RandAlg.uniformSignVec_maxOps]; omega
  · rw [RandAlg.indepRoundSignVec_maxOps]; omega

/-- Single quantized partial-coloring `RandAlg` given quantized Gaussian `(qg, qC)`. -/
noncomputable def quantizedStepAlg {m n : ℕ} (hn_ge : 100 ≤ n)
    (A' : Matrix (Fin m) (Fin n) ℝ) (qg : Fin n → ℤ) (qC : ℤ) : RandAlg (Fin n → ℝ) :=
  let T_heavy : ℝ := max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ))
  let A_light := lightZeroPadMatrix A' T_heavy
  let g_q := dequantizeVec qg
  let C_q := dequantizeScale n qC
  let g_s := (1 - 1 / (4 * (n : ℝ) ^ 2)) • g_q
  let k_sp := Nat.floor T_heavy
  (solveProgram hn_ge A_light C_q g_s k_sp).bind fun v₂' ↦
    roundCombineAlg A' T_heavy v₂'

/-- Definitional formula for `quantizedStepAlg`. -/
lemma quantizedStepAlg_def {m n : ℕ} (hn_ge : 100 ≤ n)
    (A' : Matrix (Fin m) (Fin n) ℝ) (qg : Fin n → ℤ) (qC : ℤ) :
    quantizedStepAlg hn_ge A' qg qC =
      let T_heavy : ℝ := max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ))
      let A_light := lightZeroPadMatrix A' T_heavy
      let g_q := dequantizeVec qg
      let C_q := dequantizeScale n qC
      let g_s := (1 - 1 / (4 * (n : ℝ) ^ 2)) • g_q
      let k_sp := Nat.floor T_heavy
      (solveProgram hn_ge A_light C_q g_s k_sp).bind fun v₂' ↦
        roundCombineAlg A' T_heavy v₂' := by
  rfl

/-- Worst-case operation count of `quantizedStepAlg`. -/
theorem quantizedStepAlg_maxOps_le {m n : ℕ} (hm : m ≤ n ^ 2) (hn_ge : 100 ≤ n)
    (A' : Matrix (Fin m) (Fin n) ℝ) (qg : Fin n → ℤ) (qC : ℤ) :
    (quantizedStepAlg hn_ge A' qg qC).maxOps ≤
      10 ^ 19 * ((Nat.floor (max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ)))) * n +
        n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 27 + 8 * n := by
  rw [quantizedStepAlg_def]
  let T_heavy : ℝ := max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ))
  refine (RandAlg.bind_maxOps_le _ _ (8 * n) fun v₂' _ ↦
    roundCombineAlg_maxOps A' T_heavy v₂').trans ?_
  have hCq : 1 ≤ dequantizeScale n qC := pcCgp_ge_one.trans (le_max_left _ _)
  have hsolve := solveProgram_maxOps_le_of_one_le hm hn_ge (lightZeroPadMatrix A' T_heavy) hCq
    ((1 - 1 / (4 * (n : ℝ) ^ 2)) • dequantizeVec qg)
    (fun j ↦ colNnz_lightZeroPad_le A' j T_heavy)
  exact Nat.add_le_add_right hsolve (8 * n)

private lemma measurable_comp_quantizePair {n : ℕ} {β : Type*} [MeasurableSpace β]
    (K : (Fin n → ℤ) × ℤ → β) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ K (quantizeVec p.1, quantizeScale n p.2) := by
  have hK : Measurable K := fun _ _ ↦ (Set.to_countable _).measurableSet
  exact hK.comp (measurable_quantizePair n)

/-- Measurability of the quantized partial coloring kernel on `(Fin n → ℝ) × ℝ`. -/
theorem measurable_partialColoringKernel {m n : ℕ} (hn_ge : 100 ≤ n)
    (A' : Matrix (Fin m) (Fin n) ℝ) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦
      (quantizedStepAlg hn_ge A' (quantizeVec p.1) (quantizeScale n p.2)).dist.toMeasure :=
  measurable_comp_quantizePair fun q ↦ (quantizedStepAlg hn_ge A' q.1 q.2).dist.toMeasure

/-- Kernel-based partial coloring distribution for **Theorem 2.2 (`thm:partial-coloring`)**:
- When $n < N_{\mathrm{pc}}$, returns $\delta_{\mathbf{1}}$.
- When $m > n^2$, samples uniformly from $\{\pm 1\}^n$.
- When $N_{\mathrm{pc}} \le n$ and $m \le n^2$, draws $(g, C_{\mathrm{Alg}}) \sim
  \mathcal{N}(0, 1)^{\otimes n} \times \mathrm{Unif}[C_{\mathrm{gp}}, 2 C_{\mathrm{gp}}]$,
  quantizes to an integer lattice of step $(16 n^4)^{-1}$ so the kernel factors through a
  countable type, runs `solveProgram` on the heavy-column zero-padded light matrix, rounds
  near-boundary coordinates via `indepRoundSignVec`, and assigns uniform random signs to heavy
  columns. -/
noncomputable def partialColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  if hn : partialColoringThreshold ≤ n then
    if _hm : m ≤ n ^ 2 then
      let A' := A * Matrix.diagonal Λ.diag
      ((Discrepancy.gaussianPiFin n).prod partialUnifMeasure).bind fun p ↦
        (quantizedStepAlg (partialColoringThreshold_spec.1.trans hn) A'
          (quantizeVec p.1) (quantizeScale n p.2)).dist.toMeasure
    else
      (RandAlg.uniformSignVec n).dist.toMeasure
  else
    Measure.dirac (fun _ ↦ 1)

/-- Explicit definitional formula for `partialColoring`. -/
lemma partialColoring_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) :
    partialColoring A Λ =
      if hn : partialColoringThreshold ≤ n then
        if _hm : m ≤ n ^ 2 then
          let A' := A * Matrix.diagonal Λ.diag
          ((Discrepancy.gaussianPiFin n).prod partialUnifMeasure).bind fun p ↦
            (quantizedStepAlg (partialColoringThreshold_spec.1.trans hn) A'
              (quantizeVec p.1) (quantizeScale n p.2)).dist.toMeasure
        else
          (RandAlg.uniformSignVec n).dist.toMeasure
      else
        Measure.dirac (fun _ ↦ 1) := by
  rfl

/-- `partialColoring A Λ` is always a Borel probability measure on
$\mathrm{Fin}\,n \to \mathbb{R}$. -/
instance instIsProbabilityMeasurePartialColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) : IsProbabilityMeasure (partialColoring A Λ) := by
  rw [partialColoring]
  split_ifs with hn _hm
  · refine MeasureTheory.isProbabilityMeasure_bind ?_ (.of_forall fun _ ↦ inferInstance)
    exact (measurable_partialColoringKernel (partialColoringThreshold_spec.1.trans hn)
      _).aemeasurable
  · infer_instance
  · infer_instance

/-- Worst-case arithmetic operation count budget for `partialColoring`. -/
noncomputable def partialColoringOps (m n nnz : ℕ) : ℕ :=
  if partialColoringThreshold ≤ n then
    if m ≤ n ^ 2 then
      2 * nnz + 2 * n +
        10 ^ 19 * ((Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ)))) * n + n ^ 2) *
          (Nat.log2 (n + 2) + 2) ^ 27 +
        8 * n
    else
      2 * n
  else
    n + 1

private lemma partialColoringBase_isProb (n : ℕ) :
    IsProbabilityMeasure ((Discrepancy.gaussianPiFin n).prod partialUnifMeasure) :=
  inferInstance

private lemma partialColoringKernel_aemeasurable {m n : ℕ} (hn_ge : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ) :
    AEMeasurable
      (fun p ↦ (MeasRandAlg.ofRandAlg (quantizedStepAlg hn_ge (A * Matrix.diagonal Λ.diag)
        (quantizeVec p.1) (quantizeScale n p.2))).dist)
      (MeasRandAlg.ofMeasure ((Discrepancy.gaussianPiFin n).prod partialUnifMeasure)
        (partialColoringBase_isProb n) (2 * matrixNnz A + 2 * n)).dist := by
  rw [MeasRandAlg.ofMeasure_dist]
  simp only [MeasRandAlg.ofRandAlg_dist]
  exact (measurable_partialColoringKernel hn_ge (A * Matrix.diagonal Λ.diag)).aemeasurable

/-- `MeasRandAlg` packaging `partialColoring A Λ` with its verified operation budget. -/
noncomputable def partialColoringAlg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) : MeasRandAlg (Fin n → ℝ) :=
  if hn : partialColoringThreshold ≤ n then
    if _hm : m ≤ n ^ 2 then
      (MeasRandAlg.ofMeasure ((Discrepancy.gaussianPiFin n).prod partialUnifMeasure)
        (partialColoringBase_isProb n) (2 * matrixNnz A + 2 * n)).bind
        (fun p ↦ MeasRandAlg.ofRandAlg (quantizedStepAlg
          (partialColoringThreshold_spec.1.trans hn) (A * Matrix.diagonal Λ.diag)
          (quantizeVec p.1) (quantizeScale n p.2)))
        (partialColoringKernel_aemeasurable (partialColoringThreshold_spec.1.trans hn) A Λ)
    else
      MeasRandAlg.ofRandAlg (RandAlg.uniformSignVec n)
  else
    MeasRandAlg.dirac (fun _ ↦ 1) (n + 1)

@[simp] lemma partialColoringAlg_dist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) :
    (partialColoringAlg A Λ).dist = partialColoring A Λ := by
  rw [partialColoringAlg, partialColoring_def]
  split_ifs <;> rfl

/-- Worst-case operation count of `partialColoringAlg` is bounded by `partialColoringOps`. -/
theorem partialColoringAlg_maxOps_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) :
    (partialColoringAlg A Λ).maxOps ≤ partialColoringOps m n (matrixNnz A) := by
  rw [partialColoringAlg, partialColoringOps]
  split_ifs with hn hm
  · let A' := A * Matrix.diagonal Λ.diag
    let B : ℕ := 10 ^ 19 *
      ((Nat.floor (max 1 (Real.log (n : ℝ) * (matrixNnz A : ℝ) / (n : ℝ)))) * n + n ^ 2) *
      (Nat.log2 (n + 2) + 2) ^ 27 + 8 * n
    refine (MeasRandAlg.bind_maxOps_le _ _ _ B fun p ↦ ?_).trans ?_
    · rw [MeasRandAlg.ofRandAlg_maxOps]
      refine (quantizedStepAlg_maxOps_le hm (partialColoringThreshold_spec.1.trans hn)
        A' (quantizeVec p.1) (quantizeScale n p.2)).trans ?_
      have hn_ge100 : 100 ≤ n := partialColoringThreshold_spec.1.trans hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hnnz : matrixNnz A' ≤ matrixNnz A := matrixNnz_mul_diag_le A Λ.diag
      have harg : max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ)) ≤
          max 1 (Real.log (n : ℝ) * (matrixNnz A : ℝ) / (n : ℝ)) := by
        refine max_le_max_left 1 ?_
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnnz) hlog_nn
      have hfl : Nat.floor (max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ))) ≤
          Nat.floor (max 1 (Real.log (n : ℝ) * (matrixNnz A : ℝ) / (n : ℝ))) :=
        Nat.floor_mono harg
      dsimp [B]
      gcongr
    · rw [MeasRandAlg.ofMeasure_maxOps]
      dsimp [B]
      omega
  · simp
  · simp

/-- Operation-count bound for `partialColoring`: $\tilde{O}(\mathrm{nnz}(A) + n^2)$ across all
dimensions $m, n \in \mathbb{N}$, captured explicitly by `partialColoringOps m n (matrixNnz A)`. -/
theorem partialColoringOps_le (m n nnz : ℕ) :
    partialColoringOps m n nnz ≤
      (10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 28 := by
  have hH : 1 ≤ Nat.log2 (n + 2) + 2 := by omega
  have hpow : 1 ≤ (Nat.log2 (n + 2) + 2) ^ 28 := Nat.one_le_pow 28 _ hH
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have hlog : Real.log (n : ℝ) ≤ (Nat.log2 (n + 2) + 2 : ℕ) := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log2 n + 1) := by
        exact_mod_cast Nat.lt_log2_self (n := n)
      have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log2 n + 1)) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hlt.le
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])
      have h2 : ((Nat.log2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Nat.log2 n + 1 : ℕ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
      have h3 : Nat.log2 n ≤ Nat.log2 (n + 2) :=
        (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hn0).trans (by omega))
      push_cast at h1 h2 ⊢
      have h3r : (Nat.log2 n : ℝ) ≤ (Nat.log2 (n + 2) : ℝ) := by exact_mod_cast h3
      linarith
  by_cases hn : partialColoringThreshold ≤ n <;> by_cases hm : m ≤ n ^ 2 <;>
    simp only [partialColoringOps, hn, hm, ↓reduceIte]
  · have hn_pos : 0 < n := lt_of_lt_of_le (by omega)
      (partialColoringThreshold_spec.1.trans hn)
    have hfl : Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) * n ≤
        (Nat.log2 (n + 2) + 2) * nnz + n := by
      have hdiv_nn : 0 ≤ max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ)) := by positivity
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
      have hmax_le : max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ)) ≤
          Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ) + 1 :=
        max_le (by linarith [show 0 ≤ Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ) by positivity])
          (by linarith)
      have hfl_r : (Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) : ℝ) * (n : ℝ) ≤
          (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ) + 1) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right ((Nat.floor_le hdiv_nn).trans hmax_le) (Nat.cast_nonneg n)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      rw [add_mul, div_mul_cancel₀ _ hn_ne, one_mul] at hfl_r
      have hfl_r2 : (Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) : ℝ) * (n : ℝ) ≤
          ((Nat.log2 (n + 2) + 2 : ℕ) : ℝ) * (nnz : ℝ) + (n : ℝ) :=
        hfl_r.trans (add_le_add (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg nnz)) le_rfl)
      exact_mod_cast hfl_r2
    let H := Nat.log2 (n + 2) + 2
    have hH1 : 1 ≤ H := hH
    have ha : Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) * n + n ^ 2 ≤
        H * (nnz + 2 * n ^ 2 + 1) := by
      have h1 : n + n ^ 2 ≤ H * (2 * n ^ 2) :=
        (by omega : n + n ^ 2 ≤ 2 * n ^ 2).trans (Nat.le_mul_of_pos_left _ hH1)
      have h2 : H * nnz + H * (2 * n ^ 2) ≤ H * (nnz + 2 * n ^ 2 + 1) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left H (by omega)
      calc Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) * n + n ^ 2
          ≤ (H * nnz + n) + n ^ 2 := Nat.add_le_add_right hfl _
        _ = H * nnz + (n + n ^ 2) := by omega
        _ ≤ H * nnz + H * (2 * n ^ 2) := Nat.add_le_add_left h1 _
        _ ≤ H * (nnz + 2 * n ^ 2 + 1) := h2
    have h_part1 : 10 ^ 19 * (Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) * n +
        n ^ 2) * H ^ 27 ≤ 2 * 10 ^ 19 * (nnz + n ^ 2 + 1) * H ^ 28 := by
      calc 10 ^ 19 * (Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) * n + n ^ 2) *
              H ^ 27
          ≤ 10 ^ 19 * (H * (nnz + 2 * n ^ 2 + 1)) * H ^ 27 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
        _ = 10 ^ 19 * (nnz + 2 * n ^ 2 + 1) * (H * H ^ 27) := by ring
        _ = 10 ^ 19 * (nnz + 2 * n ^ 2 + 1) * H ^ 28 := by rw [← pow_succ']
        _ ≤ 10 ^ 19 * (2 * (nnz + n ^ 2 + 1)) * H ^ 28 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * 10 ^ 19 * (nnz + n ^ 2 + 1) * H ^ 28 := by ring
    have h_part2 : 2 * nnz + 2 * n + 8 * n ≤ 10 * (nnz + n ^ 2 + 1) * H ^ 28 := by
      have h1 : 2 * nnz + 2 * n + 8 * n ≤ 10 * (nnz + n ^ 2 + 1) := by nlinarith only [hn2]
      exact h1.trans (Nat.le_mul_of_pos_right _ hpow)
    have h_tot : (2 * 10 ^ 19 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 ≤
        (10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    calc 2 * nnz + 2 * n +
          10 ^ 19 * (Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) * n + n ^ 2) *
            H ^ 27 + 8 * n
        = 10 ^ 19 * (Nat.floor (max 1 (Real.log (n : ℝ) * (nnz : ℝ) / (n : ℝ))) * n + n ^ 2) *
            H ^ 27 + (2 * nnz + 2 * n + 8 * n) := by ring
      _ ≤ 2 * 10 ^ 19 * (nnz + n ^ 2 + 1) * H ^ 28 + 10 * (nnz + n ^ 2 + 1) * H ^ 28 :=
          Nat.add_le_add h_part1 h_part2
      _ = (2 * 10 ^ 19 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 := by ring
      _ ≤ (10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 := h_tot
  · exact (by omega : 2 * n ≤ (10 ^ 20 + 10) * (nnz + n ^ 2 + 1)).trans
      (Nat.le_mul_of_pos_right _ hpow)
  · exact (by omega : n + 1 ≤ (10 ^ 20 + 10) * (nnz + n ^ 2 + 1)).trans
      (Nat.le_mul_of_pos_right _ hpow)
  · exact (by omega : n + 1 ≤ (10 ^ 20 + 10) * (nnz + n ^ 2 + 1)).trans
      (Nat.le_mul_of_pos_right _ hpow)

end PartialAlgorithm

attribute [nolint defsWithUnderscore] pcCgp pcCexp pcEta partialColoringThreshold
attribute [nolint defsWithUnderscore] partialGridScale quantizeScale dequantizeScale quantizeVec
attribute [nolint defsWithUnderscore] dequantizeVec heavyZeroPadMatrix lightZeroPadMatrix
attribute [nolint defsWithUnderscore] partialUnifMeasure quantizedStepAlg roundCombineAlg
attribute [nolint defsWithUnderscore] partialColoringAlg partialColoring partialColoringOps

end Papers.arxiv_2206_04549
