module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.GramMatrix
public import Papers.arxiv_2209_02873.SpecialPDEs
public import TauCeti.Analysis.Matrix.L2OpNorm

import Papers.arxiv_2209_02873.BenchmarkNormY
import Papers.arxiv_2209_02873.InverseNormBounds

/-!
# Benchmark Gram-Matrix Gershgorin Lower Bound (`\label{eq:normx}`, Table 2)

Exact minimum `rowDomMargin` of `gramMatX paperBenchmarkPDE N dv` for all `N ≥ 6` and `dv > 0`
(attained at `l = N - 4`, `u = 2N - 3`), yielding the all-`N` Gershgorin inverse-norm upper
bound `‖X⁻¹‖ ≤ (Real.sqrt (benchmarkGramMarginLB N dv))⁻¹` used in Table 2.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `benchmarkGramMarginLB`, `benchmarkGramMarginLB_def`, `benchmarkGramMarginLB_pos`,
  `rowDomMargin_gramMatX_paperBenchmarkPDE_ge`, `l2_opNorm_inv_paperBenchmarkPDE_le`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 5:
  - `\label{eq:normx}` and Table 2 -> `benchmarkGramMarginLB`,
    `rowDomMargin_gramMatX_paperBenchmarkPDE_ge`, `l2_opNorm_inv_paperBenchmarkPDE_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 3. Sharp Gram-Matrix Gershgorin Lower Bound (`\label{eq:normx}`, Table 2) -/

section BenchmarkGramMargin

/-- Exact minimum Gershgorin margin `(g_l - s_l)` of `gramMatX paperBenchmarkPDE N dv` for
`N ≥ 6` and `dv > 0`, attained at `l = N - 4` (`u = 2N - 3`). -/
noncomputable def benchmarkGramMarginLB (N : ℕ) (dv : ℝ) : ℝ :=
  let u : ℝ := 2 * (N : ℝ) - 3
  (240 * u ^ 6 - 860 * u ^ 4 - 180 * u ^ 2 + 200) /
    ((24 * dv) ^ 2 * u ^ 2 * (u ^ 2 - 1) * (u ^ 2 - 4))

/-- Definitional expansion of `benchmarkGramMarginLB`. -/
theorem benchmarkGramMarginLB_def (N : ℕ) (dv : ℝ) :
    benchmarkGramMarginLB N dv =
      (240 * (2 * (N : ℝ) - 3) ^ 6 - 860 * (2 * (N : ℝ) - 3) ^ 4 -
          180 * (2 * (N : ℝ) - 3) ^ 2 + 200) /
        ((24 * dv) ^ 2 * (2 * (N : ℝ) - 3) ^ 2 * ((2 * (N : ℝ) - 3) ^ 2 - 1) *
          ((2 * (N : ℝ) - 3) ^ 2 - 4)) := by rfl

private noncomputable def gramIntFn (u : ℝ) : ℝ :=
  (240 * u ^ 6 - 860 * u ^ 4 - 180 * u ^ 2 + 200) / (u ^ 2 * (u ^ 2 - 1) * (u ^ 2 - 4))

private lemma gramIntFn_pos {u : ℝ} (hu : 3 ≤ u) : 0 < gramIntFn u := by
  rw [gramIntFn]
  have hs : 9 ≤ u ^ 2 := by nlinarith
  have hnum : 240 * u ^ 6 - 860 * u ^ 4 - 180 * u ^ 2 + 200 =
      240 * (u ^ 2 - 9) ^ 3 + 5620 * (u ^ 2 - 9) ^ 2 + 42660 * (u ^ 2 - 9) + 103880 := by ring
  have ht : 0 ≤ u ^ 2 - 9 := by linarith
  have hden : 0 < u ^ 2 * (u ^ 2 - 1) * (u ^ 2 - 4) := by
    have : 0 < u ^ 2 := by linarith
    have : 0 < u ^ 2 - 1 := by linarith
    have : 0 < u ^ 2 - 4 := by linarith
    positivity
  rw [hnum]
  exact div_pos (by positivity) hden

private lemma gramIntFn_antitone {u v : ℝ} (hu : 9 ≤ u) (huv : u ≤ v) :
    gramIntFn v ≤ gramIntFn u := by
  rw [gramIntFn, gramIntFn]
  set s : ℝ := u ^ 2
  set t : ℝ := v ^ 2
  have hs81 : 81 ≤ s := by dsimp [s]; nlinarith
  have hst : s ≤ t := by dsimp [s, t]; nlinarith
  let x : ℝ := s - 81
  let y : ℝ := t - s
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hs_den : 0 < s * (s - 1) * (s - 4) := by
    have : 0 < s := by linarith
    have : 0 < s - 1 := by linarith
    have : 0 < s - 4 := by linarith
    positivity
  have ht_den : 0 < t * (t - 1) * (t - 4) := by
    have : 0 < t := by linarith
    have : 0 < t - 1 := by linarith
    have : 0 < t - 4 := by linarith
    positivity
  have hu4 : u ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hu6 : u ^ 6 = s ^ 3 := by dsimp [s]; ring
  have hv4 : v ^ 4 = t ^ 2 := by dsimp [t]; ring
  have hv6 : v ^ 6 = t ^ 3 := by dsimp [t]; ring
  rw [hv6, hv4, hu6, hu4]
  rw [div_le_div_iff₀ ht_den hs_den]
  have hsx : s = 81 + x := by dsimp [x]; ring
  have htxy : t = 81 + x + y := by dsimp [x, y]; ring
  have hid : (240 * s ^ 3 - 860 * s ^ 2 - 180 * s + 200) * (t * (t - 1) * (t - 4)) -
      (240 * t ^ 3 - 860 * t ^ 2 - 180 * t + 200) * (s * (s - 1) * (s - 4)) =
      y * (13456449800 + 339340400 * y + 2138600 * y ^ 2 +
        678680800 * x + 12835340 * x * y + 53940 * x * y ^ 2 +
        12835340 * x ^ 2 + 161820 * x ^ 2 * y + 340 * x ^ 2 * y ^ 2 +
        107880 * x ^ 3 + 680 * x ^ 3 * y + 340 * x ^ 4) := by
    rw [hsx, htxy]; ring
  have hpos : 0 ≤ y * (13456449800 + 339340400 * y + 2138600 * y ^ 2 +
      678680800 * x + 12835340 * x * y + 53940 * x * y ^ 2 +
      12835340 * x ^ 2 + 161820 * x ^ 2 * y + 340 * x ^ 2 * y ^ 2 +
      107880 * x ^ 3 + 680 * x ^ 3 * y + 340 * x ^ 4) := by positivity
  linarith

private lemma gramIntFn_le_244 {u : ℝ} (hu : 10 ≤ u) : gramIntFn u ≤ 244 := by
  rw [gramIntFn]
  set s : ℝ := u ^ 2
  let w : ℝ := s - 100
  have hw : 0 ≤ w := by dsimp [w, s]; nlinarith
  have hs_den : 0 < s * (s - 1) * (s - 4) := by
    have : 100 ≤ s := by dsimp [s]; nlinarith
    have : 0 < s := by linarith
    have : 0 < s - 1 := by linarith
    have : 0 < s - 4 := by linarith
    positivity
  have hu4 : u ^ 4 = s ^ 2 := by dsimp [s]; ring
  have hu6 : u ^ 6 = s ^ 3 := by dsimp [s]; ring
  rw [hu6, hu4]
  rw [div_le_iff₀ hs_den]
  have hsw : s = 100 + w := by dsimp [w]; ring
  have hid : 244 * (s * (s - 1) * (s - 4)) - (240 * s ^ 3 - 860 * s ^ 2 - 180 * s + 200) =
      515400 + 49156 * w + 840 * w ^ 2 + 4 * w ^ 3 := by
    rw [hsw]; ring
  have hpos : 0 ≤ 515400 + 49156 * w + 840 * w ^ 2 + 4 * w ^ 3 := by positivity
  linarith

/-- Positivity of `benchmarkGramMarginLB N dv` for `N ≥ 6` and `dv > 0`. -/
theorem benchmarkGramMarginLB_pos {N : ℕ} (hN : 6 ≤ N) {dv : ℝ} (hdv : 0 < dv) :
    0 < benchmarkGramMarginLB N dv := by
  rw [benchmarkGramMarginLB_def]
  have hNge : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : 9 ≤ 2 * (N : ℝ) - 3 := by linarith
  have hgram := gramIntFn_pos (by linarith : 3 ≤ 2 * (N : ℝ) - 3)
  have heq : (240 * (2 * (N : ℝ) - 3) ^ 6 - 860 * (2 * (N : ℝ) - 3) ^ 4 -
        180 * (2 * (N : ℝ) - 3) ^ 2 + 200) /
      ((24 * dv) ^ 2 * (2 * (N : ℝ) - 3) ^ 2 * ((2 * (N : ℝ) - 3) ^ 2 - 1) *
        ((2 * (N : ℝ) - 3) ^ 2 - 4)) =
      gramIntFn (2 * (N : ℝ) - 3) / (24 * dv) ^ 2 := by
    rw [gramIntFn, div_div]
    congr 1
    ring
  rw [heq]
  exact div_pos hgram (by positivity)

private lemma gramMatX_rowDomMargin_scaled_bench {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : 0 < dv)
    (l : Fin (N - 1)) :
    let u : ℝ := ((l.1 + 1 : ℕ) : ℝ) + N
    let p_s : ℝ → ℝ := fun t ↦ (2 * t + 5) / t
    let r_s : ℝ → ℝ := fun t ↦ (2 * t - 5) / t
    (24 * dv) ^ 2 * (gramMatX paperBenchmarkPDE N dv).rowDomMargin l =
      ((if 0 < l.1 then p_s u ^ 2 else 0) + 400 +
        (if l.1 + 1 < N - 1 then r_s u ^ 2 else 0)) -
      ((if 2 ≤ l.1 then p_s u * r_s (u - 2) else 0) +
        (if 1 ≤ l.1 then p_s u * 20 + 20 * r_s (u - 1) else 0) +
        (if l.1 + 1 < N - 1 then 20 * p_s (u + 1) + r_s u * 20 else 0) +
        (if l.1 + 2 < N - 1 then r_s u * p_s (u + 2) else 0)) := by
  intro u p_s r_s
  have hN0 : 0 < N := by omega
  let S : ℝ := 24 * dv
  have hS : 0 < S := by positivity
  have hγ : ∀ k : Fin (N - 1),
      |paperBenchmarkPDE.dz N * paperBenchmarkPDE.gammaCoeff N (k.1 + 1)| ≤ 2 := fun k ↦ by
    rw [paperBenchmarkPDE_dz_mul_gammaCoeff hN0 (Nat.succ_pos k.1)]
    have hk : (1 : ℝ) ≤ (k.1 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k.1
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hden : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) + N := by linarith
    rw [abs_of_pos (by positivity)]
    rw [div_le_iff₀ hden]; linarith
  have hPnn : ∀ i j : Fin (N - 1), 0 ≤ gramMatX paperBenchmarkPDE N dv i j :=
    gramMatX_nonneg_of_abs_mul_gamma_le_two paperBenchmarkPDE hdv hγ
  have hp_val : ∀ k : ℕ, 1 ≤ k → S * paperBenchmarkPDE.pCoeff N dv k = p_s ((k : ℝ) + N) := by
    intro k hk
    rw [paperBenchmarkPDE_pCoeff hN0 hk dv]
    have hden : (0 : ℝ) < (k : ℝ) + N := by positivity
    dsimp [S, p_s]; field_simp
  have hq_val : ∀ k : ℕ, S * paperBenchmarkPDE.qCoeff N dv k = 20 := fun k ↦ by
    rw [paperBenchmarkPDE_qCoeff]; dsimp [S]; field_simp; norm_num
  have hr_val : ∀ k : ℕ, 1 ≤ k → S * paperBenchmarkPDE.rCoeff N dv k = r_s ((k : ℝ) + N) := by
    intro k hk
    rw [paperBenchmarkPDE_rCoeff hN0 hk dv]
    have hden : (0 : ℝ) < (k : ℝ) + N := by positivity
    dsimp [S, r_s]; field_simp
  have hdiag : S ^ 2 * gramMatX paperBenchmarkPDE N dv l l =
      (if 0 < l.1 then p_s u ^ 2 else 0) + 400 +
        (if l.1 + 1 < N - 1 then r_s u ^ 2 else 0) := by
    rw [gramMatX_apply]
    simp only [↓reduceIte]
    have hl1 : 1 ≤ l.1 + 1 := Nat.succ_pos _
    have h1 : (if 0 < l.1 then S ^ 2 * paperBenchmarkPDE.pCoeff N dv (l.1 + 1) ^ 2 else 0) =
        if 0 < l.1 then p_s u ^ 2 else 0 := by
      split_ifs
      · rw [← mul_pow, hp_val _ hl1]
      · rfl
    have h2 : S ^ 2 * paperBenchmarkPDE.qCoeff N dv (l.1 + 1) ^ 2 = 400 := by
      rw [← mul_pow, hq_val]; norm_num
    have h3 : (if l.1 + 1 < N - 1 then
          S ^ 2 * paperBenchmarkPDE.rCoeff N dv (l.1 + 1) ^ 2 else 0) =
        if l.1 + 1 < N - 1 then r_s u ^ 2 else 0 := by
      split_ifs
      · rw [← mul_pow, hr_val _ hl1]
      · rfl
    calc
      S ^ 2 * ((if 0 < l.1 then paperBenchmarkPDE.pCoeff N dv (l.1 + 1) ^ 2 else 0) +
          paperBenchmarkPDE.qCoeff N dv (l.1 + 1) ^ 2 +
          if l.1 + 1 < N - 1 then paperBenchmarkPDE.rCoeff N dv (l.1 + 1) ^ 2 else 0) =
          (if 0 < l.1 then S ^ 2 * paperBenchmarkPDE.pCoeff N dv (l.1 + 1) ^ 2 else 0) +
          S ^ 2 * paperBenchmarkPDE.qCoeff N dv (l.1 + 1) ^ 2 +
          (if l.1 + 1 < N - 1 then
            S ^ 2 * paperBenchmarkPDE.rCoeff N dv (l.1 + 1) ^ 2 else 0) := by
        split_ifs <;> ring
      _ = _ := by rw [h1, h2, h3]
  have hoff := gramMatX_offDiagRowSum_of_nonneg paperBenchmarkPDE hPnn l
  have ht1 : (if h : 2 ≤ l.1 then S ^ 2 * gramMatX paperBenchmarkPDE N dv l ⟨l.1 - 2, by omega⟩
        else 0) = if 2 ≤ l.1 then p_s u * r_s (u - 2) else 0 := by
    split_ifs with h2
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 - 2, by omega⟩ := fun h ↦
        absurd (congrArg Fin.val h) (by dsimp only; omega)
      simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 - 2) by omega,
        show ¬ (l.1 - 2 + 1 = l.1) by omega, show ¬ (l.1 + 2 = l.1 - 2) by omega,
        show l.1 - 2 + 2 = l.1 by omega]
      rw [show l.1 - 2 + 3 = l.1 + 1 by omega]
      have hu2 : ((l.1 - 2 + 1 : ℕ) : ℝ) + N = u - 2 := by
        dsimp [u]; rw [Nat.cast_add, Nat.cast_sub h2]; push_cast; ring
      calc
        S ^ 2 * (paperBenchmarkPDE.rCoeff N dv (l.1 - 2 + 1) *
            paperBenchmarkPDE.pCoeff N dv (l.1 + 1)) =
            (S * paperBenchmarkPDE.pCoeff N dv (l.1 + 1)) *
            (S * paperBenchmarkPDE.rCoeff N dv (l.1 - 2 + 1)) := by ring
        _ = p_s u * r_s (u - 2) := by rw [hp_val _ (Nat.succ_pos _), hr_val _ (Nat.succ_pos _), hu2]
    · rfl
  have ht2 : (if h : 1 ≤ l.1 then S ^ 2 * gramMatX paperBenchmarkPDE N dv l ⟨l.1 - 1, by omega⟩
        else 0) = if 1 ≤ l.1 then p_s u * 20 + 20 * r_s (u - 1) else 0 := by
    split_ifs with h1
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 - 1, by omega⟩ := fun h ↦
        absurd (congrArg Fin.val h) (by dsimp only; omega)
      simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 - 1) by omega,
        show l.1 - 1 + 1 = l.1 by omega]
      rw [show l.1 - 1 + 2 = l.1 + 1 by omega]
      have hu1 : ((l.1 : ℕ) : ℝ) + N = u - 1 := by dsimp [u]; push_cast; ring
      calc
        S ^ 2 * (paperBenchmarkPDE.qCoeff N dv l.1 * paperBenchmarkPDE.pCoeff N dv (l.1 + 1) +
            paperBenchmarkPDE.rCoeff N dv l.1 * paperBenchmarkPDE.qCoeff N dv (l.1 + 1)) =
            (S * paperBenchmarkPDE.pCoeff N dv (l.1 + 1)) *
              (S * paperBenchmarkPDE.qCoeff N dv l.1) +
            (S * paperBenchmarkPDE.qCoeff N dv (l.1 + 1)) *
              (S * paperBenchmarkPDE.rCoeff N dv l.1) := by ring
        _ = p_s u * 20 + 20 * r_s (u - 1) := by
            rw [hp_val _ (Nat.succ_pos _), hq_val, hq_val, hr_val _ h1, hu1]
    · rfl
  have ht3 : (if h : l.1 + 1 < N - 1 then
        S ^ 2 * gramMatX paperBenchmarkPDE N dv l ⟨l.1 + 1, h⟩ else 0) =
      if l.1 + 1 < N - 1 then 20 * p_s (u + 1) + r_s u * 20 else 0 := by
    split_ifs with h1
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 + 1, h1⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
      simp only [hne, ↓reduceIte]
      rw [show l.1 + 1 + 1 = l.1 + 2 by omega]
      have hu1 : ((l.1 + 2 : ℕ) : ℝ) + N = u + 1 := by dsimp [u]; push_cast; ring
      calc
        S ^ 2 * (paperBenchmarkPDE.qCoeff N dv (l.1 + 1) *
              paperBenchmarkPDE.pCoeff N dv (l.1 + 2) +
            paperBenchmarkPDE.rCoeff N dv (l.1 + 1) *
              paperBenchmarkPDE.qCoeff N dv (l.1 + 2)) =
            (S * paperBenchmarkPDE.qCoeff N dv (l.1 + 1)) *
              (S * paperBenchmarkPDE.pCoeff N dv (l.1 + 2)) +
            (S * paperBenchmarkPDE.rCoeff N dv (l.1 + 1)) *
              (S * paperBenchmarkPDE.qCoeff N dv (l.1 + 2)) := by ring
        _ = 20 * p_s (u + 1) + r_s u * 20 := by
            rw [hq_val, hp_val _ (by omega), hr_val _ (Nat.succ_pos _), hq_val, hu1]
    · rfl
  have ht4 : (if h : l.1 + 2 < N - 1 then
        S ^ 2 * gramMatX paperBenchmarkPDE N dv l ⟨l.1 + 2, h⟩ else 0) =
      if l.1 + 2 < N - 1 then r_s u * p_s (u + 2) else 0 := by
    split_ifs with h2
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 + 2, h2⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
      simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 + 2) by omega,
        show ¬ (l.1 + 2 + 1 = l.1) by omega]
      rw [show l.1 + 2 + 1 = l.1 + 3 by omega]
      have hu2 : ((l.1 + 3 : ℕ) : ℝ) + N = u + 2 := by dsimp [u]; push_cast; ring
      calc
        S ^ 2 * (paperBenchmarkPDE.rCoeff N dv (l.1 + 1) *
            paperBenchmarkPDE.pCoeff N dv (l.1 + 3)) =
            (S * paperBenchmarkPDE.rCoeff N dv (l.1 + 1)) *
            (S * paperBenchmarkPDE.pCoeff N dv (l.1 + 3)) := by ring
        _ = r_s u * p_s (u + 2) := by rw [hr_val _ (Nat.succ_pos _), hp_val _ (by omega), hu2]
    · rfl
  rw [Matrix.rowDomMargin_def, Real.norm_of_nonneg (hPnn l l), mul_sub, hdiag, hoff]
  have mul_dite : ∀ (c : ℝ) (p : Prop) [Decidable p] (f : p → ℝ),
      c * (if h : p then f h else 0) = if h : p then c * f h else 0 := fun c p _ f ↦ by
    split_ifs <;> ring
  rw [mul_add, mul_add, mul_add, mul_dite, mul_dite, mul_dite, mul_dite, ht1, ht2, ht3, ht4]

/-- For every `N ≥ 6`, `dv > 0`, and row `l : Fin (N - 1)`,
`benchmarkGramMarginLB N dv ≤ (gramMatX paperBenchmarkPDE N dv).rowDomMargin l`. -/
theorem rowDomMargin_gramMatX_paperBenchmarkPDE_ge {N : ℕ} (hN : 6 ≤ N) {dv : ℝ} (hdv : 0 < dv)
    (l : Fin (N - 1)) :
    benchmarkGramMarginLB N dv ≤ (gramMatX paperBenchmarkPDE N dv).rowDomMargin l := by
  let S : ℝ := 24 * dv
  have hS : 0 < S := by positivity
  have hNge : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hscaled := gramMatX_rowDomMargin_scaled_bench (by omega) hdv l
  dsimp only at hscaled
  set u : ℝ := ((l.1 + 1 : ℕ) : ℝ) + N
  have hlb_eq : S ^ 2 * benchmarkGramMarginLB N dv = gramIntFn (2 * (N : ℝ) - 3) := by
    rw [benchmarkGramMarginLB_def, gramIntFn]; dsimp [S]; field_simp
  refine (le_of_mul_le_mul_left ?_ (pow_pos hS 2))
  rw [hlb_eq]
  change gramIntFn (2 * (N : ℝ) - 3) ≤ S ^ 2 * (gramMatX paperBenchmarkPDE N dv).rowDomMargin l
  rw [hscaled]
  let x : ℝ := (N : ℝ) - 6
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have h244_ge : ∀ (_ : 7 ≤ N), gramIntFn (2 * (N : ℝ) - 3) ≤ 244 := fun h7 ↦
    gramIntFn_le_244 (by
      have hN7 : (7 : ℝ) ≤ N := by exact_mod_cast h7
      linarith)
  have h9_val : gramIntFn 9 = 3047225 / 12474 := by
    rw [gramIntFn]; norm_num
  by_cases h0 : l.1 = 0
  · simp only [h0, lt_self_iff_false, ↓reduceIte,
      show ¬ (2 ≤ 0) by decide, show ¬ (1 ≤ 0) by decide,
      show 0 + 1 < N - 1 by omega, show 0 + 2 < N - 1 by omega, zero_add, add_zero]
    have hu_eq : u = x + 7 := by dsimp [u, x]; rw [h0]; push_cast; ring
    rw [hu_eq]
    have hx7 : (x + 7) ≠ 0 := by linarith
    have hx8 : (x + 7 + 1) ≠ 0 := by linarith
    have hx9 : (x + 7 + 2) ≠ 0 := by linarith
    have hdiff : (400 + ((2 * (x + 7) - 5) / (x + 7)) ^ 2 -
          ((20 * ((2 * (x + 7 + 1) + 5) / (x + 7 + 1)) + (2 * (x + 7) - 5) / (x + 7) * 20) +
            (2 * (x + 7) - 5) / (x + 7) * ((2 * (x + 7 + 2) + 5) / (x + 7 + 2)))) - 245 =
        (265140 + 136955 * x + 26615 * x ^ 2 + 2305 * x ^ 3 + 75 * x ^ 4) /
          ((x + 7) ^ 2 * (x + 7 + 1) * (x + 7 + 2)) := by
      field_simp; ring
    have h245 : (245 : ℝ) ≤ 400 + ((2 * (x + 7) - 5) / (x + 7)) ^ 2 -
        ((20 * ((2 * (x + 7 + 1) + 5) / (x + 7 + 1)) + (2 * (x + 7) - 5) / (x + 7) * 20) +
          (2 * (x + 7) - 5) / (x + 7) * ((2 * (x + 7 + 2) + 5) / (x + 7 + 2))) := by
      have hpos : 0 ≤ (265140 + 136955 * x + 26615 * x ^ 2 + 2305 * x ^ 3 + 75 * x ^ 4) /
          ((x + 7) ^ 2 * (x + 7 + 1) * (x + 7 + 2)) := by positivity
      linarith
    have hle245 : gramIntFn (2 * (N : ℝ) - 3) ≤ 245 := by
      have hant := gramIntFn_antitone (by norm_num) (by linarith : (9 : ℝ) ≤ 2 * (N : ℝ) - 3)
      have h9 : gramIntFn 9 ≤ 245 := by rw [gramIntFn]; norm_num
      linarith
    linarith
  · by_cases h1 : l.1 = 1
    · simp only [h1, Nat.zero_lt_succ, ↓reduceIte, le_refl,
        show ¬ (2 ≤ 1) by decide, show 1 + 1 < N - 1 by omega, show 1 + 2 < N - 1 by omega,
        zero_add]
      have hu_eq : u = x + 8 := by dsimp [u, x]; rw [h1]; push_cast; ring
      rw [hu_eq]
      have hx7p : 0 < x + 8 - 1 := by linarith
      have hx8p : 0 < x + 8 := by linarith
      have hx9p : 0 < x + 8 + 1 := by linarith
      have hx10p : 0 < x + 8 + 2 := by linarith
      have hx7 := hx7p.ne'
      have hx8 := hx8p.ne'
      have hx9 := hx9p.ne'
      have hx10 := hx10p.ne'
      have hdiff : ((2 * (x + 8) + 5) / (x + 8)) ^ 2 + 400 +
            ((2 * (x + 8) - 5) / (x + 8)) ^ 2 -
            (((2 * (x + 8) + 5) / (x + 8) * 20 + 20 * ((2 * (x + 8 - 1) - 5) / (x + 8 - 1))) +
              (20 * ((2 * (x + 8 + 1) + 5) / (x + 8 + 1)) + (2 * (x + 8) - 5) / (x + 8) * 20) +
              (2 * (x + 8) - 5) / (x + 8) * ((2 * (x + 8 + 2) + 5) / (x + 8 + 2))) - 244 =
          (182180 + 64545 * x + 7580 * x ^ 2 + 295 * x ^ 3) /
            ((x + 8 - 1) * (x + 8) ^ 2 * (x + 8 + 1) * (x + 8 + 2)) := by
        field_simp; ring
      have h244 : (244 : ℝ) ≤ ((2 * (x + 8) + 5) / (x + 8)) ^ 2 + 400 +
            ((2 * (x + 8) - 5) / (x + 8)) ^ 2 -
            (((2 * (x + 8) + 5) / (x + 8) * 20 + 20 * ((2 * (x + 8 - 1) - 5) / (x + 8 - 1))) +
              (20 * ((2 * (x + 8 + 1) + 5) / (x + 8 + 1)) + (2 * (x + 8) - 5) / (x + 8) * 20) +
              (2 * (x + 8) - 5) / (x + 8) * ((2 * (x + 8 + 2) + 5) / (x + 8 + 2))) := by
        have hpos : 0 ≤ (182180 + 64545 * x + 7580 * x ^ 2 + 295 * x ^ 3) /
            ((x + 8 - 1) * (x + 8) ^ 2 * (x + 8 + 1) * (x + 8 + 2)) := by positivity
        linarith
      by_cases hN6 : N = 6
      · have hN6_eq : 2 * (N : ℝ) - 3 = 9 := by rw [hN6]; norm_num
        have hx0 : x = 0 := by dsimp [x]; rw [hN6]; norm_num
        rw [hN6_eq, h9_val, hx0]; norm_num
      · exact (h244_ge (by omega)).trans h244
    · by_cases hm2 : l.1 + 2 < N - 1
      · have hge2 : 2 ≤ l.1 := by omega
        have hge1 : 1 ≤ l.1 := by omega
        have hp1 : l.1 + 1 < N - 1 := by omega
        have hpos0 : 0 < l.1 := by omega
        simp only [hpos0, hge2, hge1, hp1, hm2, ↓reduceIte]
        have hu_ge9 : 9 ≤ u := by
          have hl2 : (3 : ℝ) ≤ (l.1 + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ l.1 + 1)
          dsimp [u]; linarith
        have hu_le : u ≤ 2 * (N : ℝ) - 3 := by
          have hleN : l.1 + 1 + N ≤ 2 * N - 3 := by omega
          have hc : ((2 * N - 3 : ℕ) : ℝ) = 2 * (N : ℝ) - 3 := by
            rw [Nat.cast_sub (by omega : 3 ≤ 2 * N)]; push_cast; ring
          have hleR : ((l.1 + 1 + N : ℕ) : ℝ) ≤ ((2 * N - 3 : ℕ) : ℝ) := by exact_mod_cast hleN
          have hu_nat : u = ((l.1 + 1 + N : ℕ) : ℝ) := by dsimp [u]; push_cast; ring
          linarith
        have hum2 : u - 2 ≠ 0 := by linarith
        have hum1 : u - 1 ≠ 0 := by linarith
        have hu0 : u ≠ 0 := by linarith
        have hup1 : u + 1 ≠ 0 := by linarith
        have hup2 : u + 2 ≠ 0 := by linarith
        have hu21 : u ^ 2 - 1 ≠ 0 := by nlinarith
        have hu24 : u ^ 2 - 4 ≠ 0 := by nlinarith
        have hid : ((2 * u + 5) / u) ^ 2 + 400 + ((2 * u - 5) / u) ^ 2 -
            ((2 * u + 5) / u * ((2 * (u - 2) - 5) / (u - 2)) +
              ((2 * u + 5) / u * 20 + 20 * ((2 * (u - 1) - 5) / (u - 1))) +
              (20 * ((2 * (u + 1) + 5) / (u + 1)) + (2 * u - 5) / u * 20) +
              (2 * u - 5) / u * ((2 * (u + 2) + 5) / (u + 2))) = gramIntFn u := by
          rw [gramIntFn]; field_simp; ring
        rw [hid]
        exact gramIntFn_antitone hu_ge9 hu_le
      · by_cases hm1 : l.1 = N - 3
        · simp only [hm1, show 0 < N - 3 by omega, show 2 ≤ N - 3 by omega,
            show 1 ≤ N - 3 by omega, show N - 3 + 1 < N - 1 by omega,
            show ¬ (N - 3 + 2 < N - 1) by omega, ↓reduceIte, add_zero]
          have hu_eq : u = 2 * x + 10 := by
            dsimp [u, x]
            rw [hm1, Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ N)]; push_cast; ring
          rw [hu_eq]
          have hm2_p : 0 < 2 * x + 10 - 2 := by linarith
          have hm1_p : 0 < 2 * x + 10 - 1 := by linarith
          have hu_p : 0 < 2 * x + 10 := by linarith
          have hp1_p : 0 < 2 * x + 10 + 1 := by linarith
          have hm2_0 := hm2_p.ne'
          have hm1_0 := hm1_p.ne'
          have hu_0 := hu_p.ne'
          have hp1_0 := hp1_p.ne'
          have hdiff : ((2 * (2 * x + 10) + 5) / (2 * x + 10)) ^ 2 + 400 +
                ((2 * (2 * x + 10) - 5) / (2 * x + 10)) ^ 2 -
                ((2 * (2 * x + 10) + 5) / (2 * x + 10) *
                  ((2 * (2 * x + 10 - 2) - 5) / (2 * x + 10 - 2)) +
                  ((2 * (2 * x + 10) + 5) / (2 * x + 10) * 20 +
                    20 * ((2 * (2 * x + 10 - 1) - 5) / (2 * x + 10 - 1))) +
                  (20 * ((2 * (2 * x + 10 + 1) + 5) / (2 * x + 10 + 1)) +
                    (2 * (2 * x + 10) - 5) / (2 * x + 10) * 20)) - 244 =
              (244150 + 156810 * x + 33400 * x ^ 2 + 2360 * x ^ 3) /
                ((2 * x + 10 - 2) * (2 * x + 10 - 1) * (2 * x + 10) ^ 2 *
                  (2 * x + 10 + 1)) := by
            field_simp; ring
          have h244 : (244 : ℝ) ≤ ((2 * (2 * x + 10) + 5) / (2 * x + 10)) ^ 2 + 400 +
                ((2 * (2 * x + 10) - 5) / (2 * x + 10)) ^ 2 -
                ((2 * (2 * x + 10) + 5) / (2 * x + 10) *
                  ((2 * (2 * x + 10 - 2) - 5) / (2 * x + 10 - 2)) +
                  ((2 * (2 * x + 10) + 5) / (2 * x + 10) * 20 +
                    20 * ((2 * (2 * x + 10 - 1) - 5) / (2 * x + 10 - 1))) +
                  (20 * ((2 * (2 * x + 10 + 1) + 5) / (2 * x + 10 + 1)) +
                    (2 * (2 * x + 10) - 5) / (2 * x + 10) * 20)) := by
            have hpos : 0 ≤ (244150 + 156810 * x + 33400 * x ^ 2 + 2360 * x ^ 3) /
                ((2 * x + 10 - 2) * (2 * x + 10 - 1) * (2 * x + 10) ^ 2 *
                  (2 * x + 10 + 1)) := by positivity
            linarith
          by_cases hN6 : N = 6
          · have hN6_eq : 2 * (N : ℝ) - 3 = 9 := by rw [hN6]; norm_num
            have hx0 : x = 0 := by dsimp [x]; rw [hN6]; norm_num
            rw [hN6_eq, h9_val, hx0]; norm_num
          · exact (h244_ge (by omega)).trans h244
        · have hm2_eq : l.1 = N - 2 := by omega
          simp only [hm2_eq, show 0 < N - 2 by omega, show 2 ≤ N - 2 by omega,
            show 1 ≤ N - 2 by omega, show ¬ (N - 2 + 1 < N - 1) by omega,
            show ¬ (N - 2 + 2 < N - 1) by omega, ↓reduceIte, add_zero]
          have hu_eq : u = 2 * x + 11 := by
            dsimp [u, x]
            rw [hm2_eq, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
          rw [hu_eq]
          have hm2_p : 0 < 2 * x + 11 - 2 := by linarith
          have hm1_p : 0 < 2 * x + 11 - 1 := by linarith
          have hu_p : 0 < 2 * x + 11 := by linarith
          have hm2_0 := hm2_p.ne'
          have hm1_0 := hm1_p.ne'
          have hu_0 := hu_p.ne'
          have hdiff : ((2 * (2 * x + 11) + 5) / (2 * x + 11)) ^ 2 + 400 -
                ((2 * (2 * x + 11) + 5) / (2 * x + 11) *
                  ((2 * (2 * x + 11 - 2) - 5) / (2 * x + 11 - 2)) +
                  ((2 * (2 * x + 11) + 5) / (2 * x + 11) * 20 +
                    20 * ((2 * (2 * x + 11 - 1) - 5) / (2 * x + 11 - 1)))) - 245 =
              (853650 + 660650 * x + 191780 * x ^ 2 + 24760 * x ^ 3 + 1200 * x ^ 4) /
                ((2 * x + 11 - 2) * (2 * x + 11 - 1) * (2 * x + 11) ^ 2) := by
            field_simp; ring
          have h245 : (245 : ℝ) ≤ ((2 * (2 * x + 11) + 5) / (2 * x + 11)) ^ 2 + 400 -
                ((2 * (2 * x + 11) + 5) / (2 * x + 11) *
                  ((2 * (2 * x + 11 - 2) - 5) / (2 * x + 11 - 2)) +
                  ((2 * (2 * x + 11) + 5) / (2 * x + 11) * 20 +
                    20 * ((2 * (2 * x + 11 - 1) - 5) / (2 * x + 11 - 1)))) := by
            have hpos : 0 ≤ (853650 + 660650 * x + 191780 * x ^ 2 + 24760 * x ^ 3 +
                  1200 * x ^ 4) /
                ((2 * x + 11 - 2) * (2 * x + 11 - 1) * (2 * x + 11) ^ 2) := by positivity
            linarith
          have hle245 : gramIntFn (2 * (N : ℝ) - 3) ≤ 245 := by
            have hant := gramIntFn_antitone (by norm_num) (by linarith : (9 : ℝ) ≤ 2 * (N : ℝ) - 3)
            have h9 : gramIntFn 9 ≤ 245 := by rw [gramIntFn]; norm_num
            linarith
          linarith

/-- Sharp Gershgorin inverse-norm upper bound on `‖(paperBenchmarkPDE.compactMatX N dv)⁻¹‖` for
all `N ≥ 6` and `dv > 0`. -/
theorem l2_opNorm_inv_paperBenchmarkPDE_le {N : ℕ} (hN : 6 ≤ N) {dv : ℝ} (hdv : 0 < dv) :
    ‖(paperBenchmarkPDE.compactMatX N dv)⁻¹‖ ≤ (Real.sqrt (benchmarkGramMarginLB N dv))⁻¹ :=
  l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin paperBenchmarkPDE (by omega)
    (paperBenchmarkPDE_compactMatX_isStrictlyRowDiagDominant (by omega) hdv).2
    (benchmarkGramMarginLB_pos hN hdv)
    (rowDomMargin_gramMatX_paperBenchmarkPDE_ge hN hdv)

end BenchmarkGramMargin


end Papers.arxiv_2209_02873
