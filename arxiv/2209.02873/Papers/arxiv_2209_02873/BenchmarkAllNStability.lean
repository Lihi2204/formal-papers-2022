module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v3),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2209_02873.BenchmarkStieltjes
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SpecialPDEs
public import Papers.arxiv_2209_02873.VariableCoeffStability
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Papers.arxiv_2209_02873.BenchmarkNormY
import Papers.arxiv_2209_02873.ConditionNumber
import Papers.arxiv_2209_02873.SchemeMatrixEquiv

/-!
# All-`N` Positive Definiteness and Unconditional Stability of the Benchmark PDE

Proves positive definiteness of `symmPartXY paperBenchmarkPDE N dv = Y * Xᵀ + X * Yᵀ` for
**all** `N ≥ 2` and `dv > 0` via the diagonal congruence `d_i = (i + 1) * (N - 1 - i)`, and
deduces positive real parts of all roots of `D_N^1` and eigenvalues of `W`, unconditional Backward
Euler and Crank–Nicolson Schur stability, `‖(1 + W)⁻¹‖ < 1`, and `(1 + W).l2CondNumber ≤ 1 + ‖W‖`
for all `N ≥ 2` and `dv > 0`.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `paperBenchmarkPDE_symmPartXY_posDef`,
  `paperBenchmarkPDE_all_N_stability_and_conditioning`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v3`), Section 5:
  - Analytical verification for `a(z) = z + 1`, `b(z) = (z + 1)^2` on `[0, 1]` for all `N ≥ 2`,
    `dv > 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix Matrix.Norms.L2Operator

private lemma bench_md_i0_poly (x : ℝ) (hx : 0 ≤ x) :
    0 < 35757000 + 34034780 * x + 13139808 * x ^ 2 + 2615148 * x ^ 3 +
      279464 * x ^ 4 + 14832 * x ^ 5 + 288 * x ^ 6 := by positivity

private lemma bench_md_ilast_poly (x : ℝ) (hx : 0 ≤ x) :
    0 < 173871480 + 339310280 * x + 274694832 * x ^ 2 + 118118736 * x ^ 3 +
      28457792 * x ^ 4 + 3642624 * x ^ 5 + 193536 * x ^ 6 := by positivity

private lemma bench_md_int_poly (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < 2940536320 + 8836486400 * x ^ 1 + 11489494752 * x ^ 2
      + 8449960576 * x ^ 3 + 3846994304 * x ^ 4 + 1110673920 * x ^ 5
      + 198647808 * x ^ 6 + 20127744 * x ^ 7 + 884736 * x ^ 8
      + 3512192000 * y ^ 1 + 9239448640 * x ^ 1 * y ^ 1 + 10295928320 * x ^ 2 * y ^ 1
      + 6306216768 * x ^ 3 * y ^ 1 + 2294438400 * x ^ 4 * y ^ 1 + 496133376 * x ^ 5 * y ^ 1
      + 59056128 * x ^ 6 * y ^ 1 + 2985984 * x ^ 7 * y ^ 1 + 1781109792 * y ^ 2
      + 4030253600 * x ^ 1 * y ^ 2 + 3751575200 * x ^ 2 * y ^ 2 + 1841061120 * x ^ 3 * y ^ 2
      + 502786560 * x ^ 4 * y ^ 2 + 72493056 * x ^ 5 * y ^ 2 + 4313088 * x ^ 6 * y ^ 2
      + 497389792 * y ^ 3 + 945409776 * x ^ 1 * y ^ 3 + 708276480 * x ^ 2 * y ^ 3
      + 261859200 * x ^ 3 * y ^ 3 + 47831040 * x ^ 4 * y ^ 3 + 3456000 * x ^ 5 * y ^ 3
      + 82651040 * y ^ 4 + 127614240 * x ^ 1 * y ^ 4 + 72543360 * x ^ 2 * y ^ 4
      + 18040320 * x ^ 3 * y ^ 4 + 1658880 * x ^ 4 * y ^ 4 + 8176800 * y ^ 5
      + 9747024 * x ^ 1 * y ^ 5 + 3773952 * x ^ 2 * y ^ 5 + 476928 * x ^ 3 * y ^ 5
      + 446208 * y ^ 6 + 376704 * x ^ 1 * y ^ 6 + 76032 * x ^ 2 * y ^ 6
      + 10368 * y ^ 7 + 5184 * x ^ 1 * y ^ 7 := by positivity

private lemma paperBenchmarkPDE_mulVec_weight_pos {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : 0 < dv)
    (i : Fin (N - 1)) :
    0 < (symmPartXY paperBenchmarkPDE N dv *ᵥ
      fun k : Fin (N - 1) ↦ ((k.1 + 1 : ℕ) : ℝ) * ((N - 1 - k.1 : ℕ) : ℝ)) i := by
  let M := symmPartXY paperBenchmarkPDE N dv
  let d : Fin (N - 1) → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ) * ((N - 1 - k.1 : ℕ) : ℝ)
  change 0 < (M *ᵥ d) i
  have hd_pos : ∀ k : Fin (N - 1), 0 < d k := fun k ↦ by
    dsimp [d]
    have h1 : (0 : ℝ) < (k.1 + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (N - 1 - k.1 : ℕ) := by exact_mod_cast (by omega : 0 < N - 1 - k.1)
    positivity
  have hSt := paperBenchmarkPDE_symmPartXY_stieltjes hN hdv
  have hN0 : 0 < N := by omega
  let mDiag : ℝ → Bool → Bool → ℝ := fun u hL hR ↦
    (if hL then -((12 * u ^ 2 - 5) * (2 * u + 1) * (2 * u + 5)) / (288 * dv * u ^ 2) else 0) +
    (12 * u ^ 2 - 5) * 5 / (18 * dv) +
    (if hR then -((12 * u ^ 2 - 5) * (2 * u - 1) * (2 * u - 5)) / (288 * dv * u ^ 2) else 0)
  let mP1 : ℝ → ℝ := fun u ↦
    ((12 * u ^ 2 - 5) / 6) * ((2 * (u + 1) + 5) / (24 * dv * (u + 1))) +
    (5 / (6 * dv)) * (-((12 * (u + 1) ^ 2 - 5) * (2 * (u + 1) + 1)) / (24 * (u + 1))) +
    (-((12 * u ^ 2 - 5) * (2 * u - 1)) / (24 * u)) * (5 / (6 * dv)) +
    ((2 * u - 5) / (24 * dv * u)) * ((12 * (u + 1) ^ 2 - 5) / 6)
  let mP2 : ℝ → ℝ := fun u ↦
    (-((12 * u ^ 2 - 5) * (2 * u - 1)) / (24 * u)) * ((2 * (u + 2) + 5) / (24 * dv * (u + 2))) +
    ((2 * u - 5) / (24 * dv * u)) *
      (-((12 * (u + 2) ^ 2 - 5) * (2 * (u + 2) + 1)) / (24 * (u + 2)))
  have hM_diag_of : ∀ (k : Fin (N - 1)),
      M k k = mDiag (((k.1 + 1 : ℕ) : ℝ) + N) (decide (0 < k.1)) (decide (k.1 + 1 < N - 1)) := by
    intro k
    dsimp [M, mDiag]; rw [symmPartXY_apply]; simp only [↓reduceIte]
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos _
    rw [paperBenchmarkPDE_lCoeff hN0 hk1, paperBenchmarkPDE_mCoeff hN0 hk1,
      paperBenchmarkPDE_nCoeff hN0 hk1, paperBenchmarkPDE_pCoeff hN0 hk1 dv,
      paperBenchmarkPDE_qCoeff N (k.1 + 1) dv, paperBenchmarkPDE_rCoeff hN0 hk1 dv]
    have hu0 : ((k.1 + 1 : ℕ) : ℝ) + N ≠ 0 := by positivity
    congr 1 <;> [congr 1; skip]
    · by_cases h0 : 0 < k.1
      · simp [h0]; field_simp; ring
      · simp [h0]
    · field_simp; ring
    · by_cases h1 : k.1 + 1 < N - 1
      · simp [h1]; field_simp; ring
      · simp [h1]
  have hM_p1_of : ∀ (k : Fin (N - 1)) (hk : k.1 + 1 < N - 1),
      M k ⟨k.1 + 1, hk⟩ = mP1 (((k.1 + 1 : ℕ) : ℝ) + N) := by
    intro k hk
    dsimp [M, mP1]; rw [symmPartXY_apply]
    have hne : k ≠ ⟨k.1 + 1, hk⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
    simp only [hne, ↓reduceIte]
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos _
    have hk2 : 1 ≤ k.1 + 2 := by omega
    have hu1 : ((k.1 + 2 : ℕ) : ℝ) + N = (((k.1 + 1 : ℕ) : ℝ) + N) + 1 := by
      push_cast; ring
    rw [paperBenchmarkPDE_mCoeff hN0 hk1, paperBenchmarkPDE_nCoeff hN0 hk1,
      paperBenchmarkPDE_qCoeff N (k.1 + 1) dv, paperBenchmarkPDE_rCoeff hN0 hk1 dv,
      paperBenchmarkPDE_lCoeff hN0 hk2, paperBenchmarkPDE_mCoeff hN0 hk2,
      paperBenchmarkPDE_pCoeff hN0 hk2 dv, paperBenchmarkPDE_qCoeff N (k.1 + 2) dv, hu1]
  have hM_p2_of : ∀ (k : Fin (N - 1)) (hk : k.1 + 2 < N - 1),
      M k ⟨k.1 + 2, hk⟩ = mP2 (((k.1 + 1 : ℕ) : ℝ) + N) := by
    intro k hk
    dsimp [M, mP2]; rw [symmPartXY_apply]
    have hne : k ≠ ⟨k.1 + 2, hk⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
    simp only [hne, ↓reduceIte, show ¬ (k.1 + 1 = k.1 + 2) by omega,
      show ¬ (k.1 + 2 + 1 = k.1) by omega]
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos _
    have hk3 : 1 ≤ k.1 + 3 := by omega
    have hu2 : ((k.1 + 3 : ℕ) : ℝ) + N = (((k.1 + 1 : ℕ) : ℝ) + N) + 2 := by
      push_cast; ring
    rw [paperBenchmarkPDE_nCoeff hN0 hk1, paperBenchmarkPDE_rCoeff hN0 hk1 dv,
      paperBenchmarkPDE_lCoeff hN0 hk3, paperBenchmarkPDE_pCoeff hN0 hk3 dv, hu2]
  have hM_sym : ∀ r s : Fin (N - 1), M r s = M s r := fun r s ↦ by
    have hh := congr_fun (congr_fun (symmPartXY_isHermitian paperBenchmarkPDE N dv).eq r) s
    simpa [Matrix.conjTranspose_apply] using hh.symm
  have hM_m1_of : ∀ (k : Fin (N - 1)) (hk : 1 ≤ k.1),
      M k ⟨k.1 - 1, by omega⟩ = mP1 (((k.1 : ℕ) : ℝ) + N) := fun k hk ↦ by
    have hlt : k.1 - 1 + 1 < N - 1 := by omega
    calc
      M k ⟨k.1 - 1, by omega⟩
          = M ⟨k.1 - 1, by omega⟩ k := hM_sym k ⟨k.1 - 1, by omega⟩
      _ = M ⟨k.1 - 1, by omega⟩ ⟨(⟨k.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1, hlt⟩ :=
            congrArg _ (Fin.ext (by dsimp only; omega))
      _ = mP1 (((k.1 - 1 + 1 : ℕ) : ℝ) + N) := hM_p1_of ⟨k.1 - 1, by omega⟩ hlt
      _ = mP1 (((k.1 : ℕ) : ℝ) + N) := by rw [Nat.sub_add_cancel hk]
  have hM_m2_of : ∀ (k : Fin (N - 1)) (hk : 2 ≤ k.1),
      M k ⟨k.1 - 2, by omega⟩ = mP2 (((k.1 - 1 : ℕ) : ℝ) + N) := fun k hk ↦ by
    have hlt : k.1 - 2 + 2 < N - 1 := by omega
    calc
      M k ⟨k.1 - 2, by omega⟩
          = M ⟨k.1 - 2, by omega⟩ k := hM_sym k ⟨k.1 - 2, by omega⟩
      _ = M ⟨k.1 - 2, by omega⟩ ⟨(⟨k.1 - 2, by omega⟩ : Fin (N - 1)).1 + 2, hlt⟩ :=
            congrArg _ (Fin.ext (by dsimp only; omega))
      _ = mP2 (((k.1 - 2 + 1 : ℕ) : ℝ) + N) := hM_p2_of ⟨k.1 - 2, by omega⟩ hlt
      _ = mP2 (((k.1 - 1 : ℕ) : ℝ) + N) := by
            rw [show k.1 - 2 + 1 = k.1 - 1 by omega]
  by_cases hN3 : N = 3
  · subst hN3
    let k0 : Fin (3 - 1) := ⟨0, by decide⟩
    let k1 : Fin (3 - 1) := ⟨1, by decide⟩
    fin_cases i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change 0 < M k0 k0 * d k0 + M k0 ⟨k0.1 + 1, by decide⟩ * d ⟨k0.1 + 1, by decide⟩
      rw [hM_diag_of k0, hM_p1_of k0 (by decide)]
      have hd0 : d k0 = 2 := by dsimp [d, k0]; norm_num
      have hd1 : d ⟨k0.1 + 1, by decide⟩ = 2 := by dsimp [d, k0]; norm_num
      rw [hd0, hd1]
      calc
        0 < (11585 : ℝ) / (256 * dv) := by positivity
        _ = mDiag (((k0.1 + 1 : ℕ) : ℝ) + (3 : ℕ)) (decide (0 < k0.1))
              (decide (k0.1 + 1 < 3 - 1)) * 2 +
            mP1 (((k0.1 + 1 : ℕ) : ℝ) + (3 : ℕ)) * 2 := by
          dsimp [mDiag, mP1, k0]; norm_num; field_simp; ring
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change 0 < M k1 ⟨k1.1 - 1, by decide⟩ * d ⟨k1.1 - 1, by decide⟩ + M k1 k1 * d k1
      rw [hM_m1_of k1 (by decide), hM_diag_of k1]
      have hd0 : d ⟨k1.1 - 1, by decide⟩ = 2 := by dsimp [d, k1]; norm_num
      have hd1 : d k1 = 2 := by dsimp [d, k1]; norm_num
      rw [hd0, hd1]
      calc
        0 < (1495 : ℝ) / (16 * dv) := by positivity
        _ = mP1 (((k1.1 : ℕ) : ℝ) + (3 : ℕ)) * 2 +
            mDiag (((k1.1 + 1 : ℕ) : ℝ) + (3 : ℕ)) (decide (0 < k1.1))
              (decide (k1.1 + 1 < 3 - 1)) * 2 := by
          dsimp [mDiag, mP1, k1]; norm_num; field_simp; ring
  · by_cases hN4 : N = 4
    · subst hN4
      let k0 : Fin (4 - 1) := ⟨0, by decide⟩
      let k1 : Fin (4 - 1) := ⟨1, by decide⟩
      let k2 : Fin (4 - 1) := ⟨2, by decide⟩
      fin_cases i
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change 0 < M k0 k0 * d k0 + M k0 ⟨k0.1 + 1, by decide⟩ * d ⟨k0.1 + 1, by decide⟩ +
          M k0 ⟨k0.1 + 2, by decide⟩ * d ⟨k0.1 + 2, by decide⟩
        rw [hM_diag_of k0, hM_p1_of k0 (by decide), hM_p2_of k0 (by decide)]
        have hd0 : d k0 = 3 := by dsimp [d, k0]; norm_num
        have hd1 : d ⟨k0.1 + 1, by decide⟩ = 4 := by dsimp [d, k0]; norm_num
        have hd2 : d ⟨k0.1 + 2, by decide⟩ = 3 := by dsimp [d, k0]; norm_num
        rw [hd0, hd1, hd2]
        calc
          0 < (19865 : ℝ) / (336 * dv) := by positivity
          _ = mDiag (((k0.1 + 1 : ℕ) : ℝ) + (4 : ℕ)) (decide (0 < k0.1))
                (decide (k0.1 + 1 < 4 - 1)) * 3 +
              mP1 (((k0.1 + 1 : ℕ) : ℝ) + (4 : ℕ)) * 4 +
              mP2 (((k0.1 + 1 : ℕ) : ℝ) + (4 : ℕ)) * 3 := by
            dsimp [mDiag, mP1, mP2, k0]; norm_num; field_simp; ring
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change 0 < M k1 ⟨k1.1 - 1, by decide⟩ * d ⟨k1.1 - 1, by decide⟩ + M k1 k1 * d k1 +
          M k1 ⟨k1.1 + 1, by decide⟩ * d ⟨k1.1 + 1, by decide⟩
        rw [hM_m1_of k1 (by decide), hM_diag_of k1, hM_p1_of k1 (by decide)]
        have hd0 : d ⟨k1.1 - 1, by decide⟩ = 3 := by dsimp [d, k1]; norm_num
        have hd1 : d k1 = 4 := by dsimp [d, k1]; norm_num
        have hd2 : d ⟨k1.1 + 1, by decide⟩ = 3 := by dsimp [d, k1]; norm_num
        rw [hd0, hd1, hd2]
        calc
          0 < (1148647 : ℝ) / (9072 * dv) := by positivity
          _ = mP1 (((k1.1 : ℕ) : ℝ) + (4 : ℕ)) * 3 +
              mDiag (((k1.1 + 1 : ℕ) : ℝ) + (4 : ℕ)) (decide (0 < k1.1))
                (decide (k1.1 + 1 < 4 - 1)) * 4 +
              mP1 (((k1.1 + 1 : ℕ) : ℝ) + (4 : ℕ)) * 3 := by
            dsimp [mDiag, mP1, k1]; norm_num; field_simp; ring
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change 0 < M k2 ⟨k2.1 - 2, by decide⟩ * d ⟨k2.1 - 2, by decide⟩ +
          M k2 ⟨k2.1 - 1, by decide⟩ * d ⟨k2.1 - 1, by decide⟩ + M k2 k2 * d k2
        rw [hM_m2_of k2 (by decide), hM_m1_of k2 (by decide), hM_diag_of k2]
        have hd0 : d ⟨k2.1 - 2, by decide⟩ = 3 := by dsimp [d, k2]; norm_num
        have hd1 : d ⟨k2.1 - 1, by decide⟩ = 4 := by dsimp [d, k2]; norm_num
        have hd2 : d k2 = 3 := by dsimp [d, k2]; norm_num
        rw [hd0, hd1, hd2]
        calc
          0 < (1448929 : ℝ) / (7056 * dv) := by positivity
          _ = mP2 (((k2.1 - 1 : ℕ) : ℝ) + (4 : ℕ)) * 3 +
              mP1 (((k2.1 : ℕ) : ℝ) + (4 : ℕ)) * 4 +
              mDiag (((k2.1 + 1 : ℕ) : ℝ) + (4 : ℕ)) (decide (0 < k2.1))
                (decide (k2.1 + 1 < 4 - 1)) * 3 := by
            dsimp [mDiag, mP1, mP2, k2]; norm_num; field_simp; ring
    · have hrow_mul : (M *ᵥ d) i =
          (if h : 2 ≤ i.1 then M i ⟨i.1 - 2, by omega⟩ * d ⟨i.1 - 2, by omega⟩ else 0) +
          (if h : 1 ≤ i.1 then M i ⟨i.1 - 1, by omega⟩ * d ⟨i.1 - 1, by omega⟩ else 0) +
          M i i * d i +
          (if h : i.1 + 1 < N - 1 then M i ⟨i.1 + 1, h⟩ * d ⟨i.1 + 1, h⟩ else 0) +
          (if h : i.1 + 2 < N - 1 then M i ⟨i.1 + 2, h⟩ * d ⟨i.1 + 2, h⟩ else 0) := by
        rw [Matrix.mulVec, dotProduct]
        let f : Fin (N - 1) → ℝ := fun j ↦ M i j * d j
        change (∑ j : Fin (N - 1), f j) = _
        have hf_split : ∀ j : Fin (N - 1), f j =
            (if j.1 + 2 = i.1 then f j else 0) + (if j.1 + 1 = i.1 then f j else 0) +
              (if j = i then f j else 0) + (if i.1 + 1 = j.1 then f j else 0) +
              (if i.1 + 2 = j.1 then f j else 0) := fun j ↦ by
          by_cases hji : j = i
          · subst hji
            simp only [show ¬ (j.1 + 2 = j.1) by omega, show ¬ (j.1 + 1 = j.1) by omega,
              ↓reduceIte, zero_add, add_zero]
          · have hM0 : ¬ (j.1 + 2 = i.1) → ¬ (j.1 + 1 = i.1) → ¬ (i.1 + 1 = j.1) →
                ¬ (i.1 + 2 = j.1) → f j = 0 := fun c1 c2 c3 c4 ↦ by
              have hij : i ≠ j := fun h ↦ hji h.symm
              have hMzero : M i j = 0 := by
                dsimp [M]; rw [symmPartXY_apply]
                simp only [hij, c1, c2, c3, c4, ↓reduceIte]
              simp [f, hMzero]
            by_cases c1 : j.1 + 2 = i.1 <;> by_cases c2 : j.1 + 1 = i.1 <;>
              by_cases c3 : i.1 + 1 = j.1 <;> by_cases c4 : i.1 + 2 = j.1 <;>
              simp only [c1, c2, c3, c4, hji, ↓reduceIte, zero_add, add_zero] <;>
              first | omega | exact hM0 c1 c2 c3 c4
        rw [Finset.sum_congr rfl fun j _ ↦ hf_split j, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have sum_sub : ∀ d0 : ℕ, (∑ j : Fin (N - 1), if j.1 + d0 = i.1 then f j else 0) =
            if h : d0 ≤ i.1 then f ⟨i.1 - d0, by omega⟩ else 0 := fun d0 ↦ by
          split_ifs with hd
          · rw [Finset.sum_eq_single ⟨i.1 - d0, by omega⟩]
            · simp [Nat.sub_add_cancel hd]
            · intro k _ hk; rw [ite_eq_right_iff]; intro hkd
              exact absurd (Fin.ext (by dsimp only; omega)) hk
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hkd ↦ by omega
        have sum_add : ∀ d0 : ℕ, (∑ j : Fin (N - 1), if i.1 + d0 = j.1 then f j else 0) =
            if h : i.1 + d0 < N - 1 then f ⟨i.1 + d0, h⟩ else 0 := fun d0 ↦ by
          split_ifs with hd
          · rw [Finset.sum_eq_single ⟨i.1 + d0, hd⟩]
            · simp
            · intro k _ hk; rw [ite_eq_right_iff]; intro hkd
              exact absurd (Fin.ext (by dsimp only; omega)) hk
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hkd ↦ by omega
        have s3 : (∑ j : Fin (N - 1), if j = i then f j else 0) = f i := by simp
        rw [sum_sub 2, sum_sub 1, s3, sum_add 1, sum_add 2]
      rw [hrow_mul]
      by_cases hN2 : N = 2
      · subst hN2
        have h1 : ¬ (2 ≤ i.1) := by omega
        have h2 : ¬ (1 ≤ i.1) := by omega
        have h3 : ¬ (i.1 + 1 < 2 - 1) := by omega
        have h4 : ¬ (i.1 + 2 < 2 - 1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte, zero_add, add_zero]
        simpa using mul_pos (hSt.1 i) (hd_pos i)
      · have hN5 : 5 ≤ N := by omega
        have hN5R : (5 : ℝ) ≤ N := by exact_mod_cast hN5
        by_cases hi0 : i.1 = 0
        · have h2 : ¬ (2 ≤ i.1) := by omega
          have h1 : ¬ (1 ≤ i.1) := by omega
          have hp1 : i.1 + 1 < N - 1 := by omega
          have hp2 : i.1 + 2 < N - 1 := by omega
          simp only [h2, h1, hp1, hp2, ↓reduceDIte, zero_add]
          rw [hM_diag_of i, hM_p1_of i hp1, hM_p2_of i hp2]
          have hL : decide (0 < i.1) = false := by simp [hi0]
          have hR : decide (i.1 + 1 < N - 1) = true := by simp [hp1]
          rw [hL, hR]
          let x : ℝ := (N : ℝ) - 4
          have hx : 0 ≤ x := by dsimp [x]; linarith
          let u : ℝ := ((i.1 + 1 : ℕ) : ℝ) + N
          have hux : u = x + 5 := by dsimp [u, x]; rw [hi0]; push_cast; ring
          have hu_pos : 0 < u := by linarith
          have hu1_pos : 0 < u + 1 := by linarith
          have hu2_pos : 0 < u + 2 := by linarith
          have hd0 : d i = x + 3 := by
            dsimp [d, x]
            rw [Nat.cast_sub (by omega : i.1 ≤ N - 1), hi0, Nat.cast_sub (by omega : 1 ≤ N)]
            push_cast; ring
          have hd1 : d ⟨i.1 + 1, hp1⟩ = 2 * (x + 2) := by
            dsimp [d, x]
            rw [Nat.cast_sub (by omega : i.1 + 1 ≤ N - 1), hi0,
              Nat.cast_sub (by omega : 1 ≤ N)]
            push_cast; ring
          have hd2 : d ⟨i.1 + 2, hp2⟩ = 3 * (x + 1) := by
            dsimp [d, x]
            rw [Nat.cast_sub (by omega : i.1 + 2 ≤ N - 1), hi0,
              Nat.cast_sub (by omega : 1 ≤ N)]
            push_cast; ring
          rw [hd0, hd1, hd2]
          change 0 < mDiag u false true * (x + 3) +
            mP1 u * (2 * (x + 2)) + mP2 u * (3 * (x + 1))
          have hscaled : mDiag u false true * (x + 3) +
              mP1 u * (2 * (x + 2)) + mP2 u * (3 * (x + 1)) =
              (35757000 + 34034780 * x + 13139808 * x ^ 2 + 2615148 * x ^ 3 +
                279464 * x ^ 4 + 14832 * x ^ 5 + 288 * x ^ 6) /
                (576 * dv * u ^ 2 * (u + 1) * (u + 2)) := by
            dsimp [mDiag, mP1, mP2]
            have hu0 : u ≠ 0 := hu_pos.ne'
            have hu1 : u + 1 ≠ 0 := hu1_pos.ne'
            have hu2 : u + 2 ≠ 0 := hu2_pos.ne'
            field_simp; rw [hux]; ring
          rw [hscaled]
          exact div_pos (bench_md_i0_poly x hx) (by positivity)
        · by_cases hilast : i.1 = N - 2
          · have h2 : 2 ≤ i.1 := by omega
            have h1 : 1 ≤ i.1 := by omega
            have hp1 : ¬ (i.1 + 1 < N - 1) := by omega
            have hp2 : ¬ (i.1 + 2 < N - 1) := by omega
            simp only [h2, h1, hp1, hp2, ↓reduceDIte, add_zero]
            rw [hM_m2_of i h2, hM_m1_of i h1, hM_diag_of i]
            have hL : decide (0 < i.1) = true := by simp [show 0 < i.1 by omega]
            have hR : decide (i.1 + 1 < N - 1) = false := by simp [hp1]
            rw [hL, hR]
            let x : ℝ := (N : ℝ) - 4
            have hx : 0 ≤ x := by dsimp [x]; linarith
            let u : ℝ := ((i.1 + 1 : ℕ) : ℝ) + N
            have hiR : (i.1 : ℝ) = (N : ℝ) - 2 := by
              rw [hilast, Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
            have hux : u = 2 * x + 7 := by dsimp [u, x]; push_cast; rw [hiR]; ring
            have hum2 : (((i.1 - 1 : ℕ) : ℝ) + N) = u - 2 := by
              dsimp [u]; rw [Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
            have hum1 : ((i.1 : ℝ) + N) = u - 1 := by dsimp [u]; push_cast; ring
            have hdm2 : d ⟨i.1 - 2, by omega⟩ = 3 * (x + 1) := by
              dsimp [d, x]
              rw [Nat.cast_add, Nat.cast_sub (by omega : i.1 - 2 ≤ N - 1),
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub h2]
              push_cast; rw [hiR]; ring
            have hdm1 : d ⟨i.1 - 1, by omega⟩ = 2 * (x + 2) := by
              dsimp [d, x]
              rw [Nat.cast_add, Nat.cast_sub (by omega : i.1 - 1 ≤ N - 1),
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub h1]
              push_cast; rw [hiR]; ring
            have hdlast : d i = x + 3 := by
              dsimp [d, x]
              rw [Nat.cast_sub (by omega : i.1 ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N)]
              push_cast; rw [hiR]; ring
            rw [hum2, hum1, hdm2, hdm1, hdlast]
            have hum2_pos : 0 < u - 2 := by linarith
            have hum1_pos : 0 < u - 1 := by linarith
            have hu_pos : 0 < u := by linarith
            change 0 < mP2 (u - 2) * (3 * (x + 1)) + mP1 (u - 1) * (2 * (x + 2)) +
              mDiag u true false * (x + 3)
            have hscaled : mP2 (u - 2) * (3 * (x + 1)) + mP1 (u - 1) * (2 * (x + 2)) +
                mDiag u true false * (x + 3) =
                (173871480 + 339310280 * x + 274694832 * x ^ 2 + 118118736 * x ^ 3 +
                  28457792 * x ^ 4 + 3642624 * x ^ 5 + 193536 * x ^ 6) /
                  (576 * dv * (u - 2) * (u - 1) * u ^ 2) := by
              dsimp [mDiag, mP1, mP2]
              have hm2_0 : u - 2 ≠ 0 := hum2_pos.ne'
              have hm1_0 : u - 1 ≠ 0 := hum1_pos.ne'
              have hu0 : u ≠ 0 := hu_pos.ne'
              have h_add2 : u - 2 + 2 = u := by ring
              have h_m1p1 : u - 1 + 1 = u := by ring
              rw [h_add2, h_m1p1]
              field_simp; rw [hux]; ring
            rw [hscaled]
            exact div_pos (bench_md_ilast_poly x hx) (by positivity)
          · have hi_ge1 : 1 ≤ i.1 := by omega
            have hi_lt : i.1 + 1 < N - 1 := by omega
            let x : ℝ := (i.1 : ℝ) - 1
            let y : ℝ := (N : ℝ) - 3 - i.1
            have hx : 0 ≤ x := by
              have : (1 : ℝ) ≤ i.1 := by exact_mod_cast hi_ge1
              dsimp [x]; linarith
            have hy : 0 ≤ y := by
              have : (i.1 : ℝ) ≤ N - 3 := by
                have hle : i.1 + 3 ≤ N := by omega
                have hleR : ((i.1 + 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast hle
                push_cast at hleR; linarith
              dsimp [y]; linarith
            let u : ℝ := ((i.1 + 1 : ℕ) : ℝ) + N
            have hu_eq : u = 2 * x + y + 6 := by dsimp [u, x, y]; push_cast; ring
            have hum2_pos : 0 < u - 2 := by linarith
            have hum1_pos : 0 < u - 1 := by linarith
            have hu_pos : 0 < u := by linarith
            have hup1_pos : 0 < u + 1 := by linarith
            have hup2_pos : 0 < u + 2 := by linarith
            have ht1_eq : (if h : 2 ≤ i.1 then M i ⟨i.1 - 2, by omega⟩ * d ⟨i.1 - 2, by omega⟩
                else 0) = mP2 (u - 2) * (x * (y + 4)) := by
              by_cases h2 : 2 ≤ i.1
              · simp only [h2, ↓reduceDIte, hM_m2_of i h2]
                have hum2 : (((i.1 - 1 : ℕ) : ℝ) + N) = u - 2 := by
                  dsimp [u]; rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ i.1)]; push_cast; ring
                have hd_eq : d ⟨i.1 - 2, by omega⟩ = x * (y + 4) := by
                  dsimp [d, x, y]
                  rw [Nat.cast_add, Nat.cast_sub (by omega : i.1 - 2 ≤ N - 1),
                    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub h2]; push_cast; ring
                rw [hum2, hd_eq]
              · simp only [h2, ↓reduceDIte]
                have hx0 : x = 0 := by
                  have : i.1 = 1 := by omega
                  dsimp [x]; rw [this]; norm_num
                rw [hx0]; ring
            have ht2_eq : (if h : 1 ≤ i.1 then M i ⟨i.1 - 1, by omega⟩ * d ⟨i.1 - 1, by omega⟩
                else 0) = mP1 (u - 1) * ((x + 1) * (y + 3)) := by
              simp only [hi_ge1, ↓reduceDIte, hM_m1_of i hi_ge1]
              have hum1 : ((i.1 : ℝ) + N) = u - 1 := by dsimp [u]; push_cast; ring
              have hd_eq : d ⟨i.1 - 1, by omega⟩ = (x + 1) * (y + 3) := by
                dsimp [d, x, y]
                rw [Nat.cast_add, Nat.cast_sub (by omega : i.1 - 1 ≤ N - 1),
                  Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hi_ge1]; push_cast; ring
              rw [hum1, hd_eq]
            have ht3_eq : M i i * d i = mDiag u true true * ((x + 2) * (y + 2)) := by
              rw [hM_diag_of i]
              simp only [show decide (0 < i.1) = true by simp; omega,
                show decide (i.1 + 1 < N - 1) = true by simp; omega]
              have hd_eq : d i = (x + 2) * (y + 2) := by
                dsimp [d, x, y]
                rw [Nat.cast_sub (by omega : i.1 ≤ N - 1),
                  Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
              rw [hd_eq]
            have ht4_eq : (if h : i.1 + 1 < N - 1 then M i ⟨i.1 + 1, h⟩ * d ⟨i.1 + 1, h⟩
                else 0) = mP1 u * ((x + 3) * (y + 1)) := by
              simp only [hi_lt, ↓reduceDIte, hM_p1_of i hi_lt]
              have hd_eq : d ⟨i.1 + 1, hi_lt⟩ = (x + 3) * (y + 1) := by
                dsimp [d, x, y]
                rw [Nat.cast_sub (by omega : i.1 + 1 ≤ N - 1),
                  Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
              rw [hd_eq]
            have ht5_eq : (if h : i.1 + 2 < N - 1 then M i ⟨i.1 + 2, h⟩ * d ⟨i.1 + 2, h⟩
                else 0) = mP2 u * ((x + 4) * y) := by
              by_cases hp2 : i.1 + 2 < N - 1
              · simp only [hp2, ↓reduceDIte, hM_p2_of i hp2]
                have hd_eq : d ⟨i.1 + 2, hp2⟩ = (x + 4) * y := by
                  dsimp [d, x, y]
                  rw [Nat.cast_sub (by omega : i.1 + 2 ≤ N - 1),
                    Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
                rw [hd_eq]
              · simp only [hp2, ↓reduceDIte]
                have hy0 : y = 0 := by
                  have hiN : i.1 = N - 3 := by omega
                  dsimp [y]; rw [hiN, Nat.cast_sub (by omega : 3 ≤ N)]; ring
                rw [hy0]; ring
            rw [ht1_eq, ht2_eq, ht3_eq, ht4_eq, ht5_eq]
            have hscaled : mP2 (u - 2) * (x * (y + 4)) + mP1 (u - 1) * ((x + 1) * (y + 3)) +
                mDiag u true true * ((x + 2) * (y + 2)) + mP1 u * ((x + 3) * (y + 1)) +
                mP2 u * ((x + 4) * y) =
                (2940536320 + 8836486400 * x ^ 1 + 11489494752 * x ^ 2
                  + 8449960576 * x ^ 3 + 3846994304 * x ^ 4 + 1110673920 * x ^ 5
                  + 198647808 * x ^ 6 + 20127744 * x ^ 7 + 884736 * x ^ 8
                  + 3512192000 * y ^ 1 + 9239448640 * x ^ 1 * y ^ 1
                  + 10295928320 * x ^ 2 * y ^ 1 + 6306216768 * x ^ 3 * y ^ 1
                  + 2294438400 * x ^ 4 * y ^ 1 + 496133376 * x ^ 5 * y ^ 1
                  + 59056128 * x ^ 6 * y ^ 1 + 2985984 * x ^ 7 * y ^ 1 + 1781109792 * y ^ 2
                  + 4030253600 * x ^ 1 * y ^ 2 + 3751575200 * x ^ 2 * y ^ 2
                  + 1841061120 * x ^ 3 * y ^ 2 + 502786560 * x ^ 4 * y ^ 2
                  + 72493056 * x ^ 5 * y ^ 2 + 4313088 * x ^ 6 * y ^ 2 + 497389792 * y ^ 3
                  + 945409776 * x ^ 1 * y ^ 3 + 708276480 * x ^ 2 * y ^ 3
                  + 261859200 * x ^ 3 * y ^ 3 + 47831040 * x ^ 4 * y ^ 3
                  + 3456000 * x ^ 5 * y ^ 3 + 82651040 * y ^ 4 + 127614240 * x ^ 1 * y ^ 4
                  + 72543360 * x ^ 2 * y ^ 4 + 18040320 * x ^ 3 * y ^ 4
                  + 1658880 * x ^ 4 * y ^ 4 + 8176800 * y ^ 5 + 9747024 * x ^ 1 * y ^ 5
                  + 3773952 * x ^ 2 * y ^ 5 + 476928 * x ^ 3 * y ^ 5 + 446208 * y ^ 6
                  + 376704 * x ^ 1 * y ^ 6 + 76032 * x ^ 2 * y ^ 6 + 10368 * y ^ 7
                  + 5184 * x ^ 1 * y ^ 7) /
                  (576 * dv * (u - 2) * (u - 1) * u ^ 2 * (u + 1) * (u + 2)) := by
              dsimp [mDiag, mP1, mP2]
              have hm2_0 : u - 2 ≠ 0 := hum2_pos.ne'
              have hm1_0 : u - 1 ≠ 0 := hum1_pos.ne'
              have hu0 : u ≠ 0 := hu_pos.ne'
              have hp1_0 : u + 1 ≠ 0 := hup1_pos.ne'
              have hp2_0 : u + 2 ≠ 0 := hup2_pos.ne'
              have h_add2 : u - 2 + 2 = u := by ring
              have h_m1p1 : u - 1 + 1 = u := by ring
              rw [h_add2, h_m1p1]
              field_simp; rw [hu_eq]; ring
            rw [hscaled]
            exact div_pos (bench_md_int_poly x y hx hy) (by positivity)

/-- Positive definiteness of `Y * Xᵀ + X * Yᵀ` for `paperBenchmarkPDE` for **all** `N ≥ 2` and
`dv > 0`, proved via diagonal congruence `d_i = (i + 1) * (N - 1 - i)`. -/
theorem paperBenchmarkPDE_symmPartXY_posDef {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : 0 < dv) :
    (symmPartXY paperBenchmarkPDE N dv).PosDef := by
  let M := symmPartXY paperBenchmarkPDE N dv
  change M.PosDef
  let d : Fin (N - 1) → ℝ := fun i ↦ ((i.1 + 1 : ℕ) : ℝ) * ((N - 1 - i.1 : ℕ) : ℝ)
  have hd_pos : ∀ i : Fin (N - 1), 0 < d i := fun i ↦ by
    dsimp [d]
    have h1 : (0 : ℝ) < (i.1 + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (N - 1 - i.1 : ℕ) := by exact_mod_cast (by omega : 0 < N - 1 - i.1)
    positivity
  let D := Matrix.diagonal d
  let MD := D * M * D
  have hMD_herm : MD.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp [MD, D]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hMh : Mᵀ = M := by
      simpa [Matrix.IsHermitian] using (symmPartXY_isHermitian paperBenchmarkPDE N dv).eq
    rw [hMh, Matrix.mul_assoc]
  have hSt := paperBenchmarkPDE_symmPartXY_stieltjes hN hdv
  have hMd_pos : ∀ i : Fin (N - 1), 0 < (M *ᵥ d) i :=
    paperBenchmarkPDE_mulVec_weight_pos hN hdv
  have hMD_diag : ∀ i : Fin (N - 1), 0 ≤ MD i i := fun i ↦ by
    dsimp [MD, D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_nonneg (mul_nonneg (hd_pos i).le (hSt.1 i).le) (hd_pos i).le
  have hMD_dom : MD.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
    intro i
    have hMD_ii : MD i i = d i * M i i * d i := by
      dsimp [MD, D]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hMD_ij : ∀ j : Fin (N - 1), i ≠ j → MD i j ≤ 0 := fun j hij ↦ by
      dsimp [MD, D]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hneg := mul_nonpos_of_nonneg_of_nonpos (hd_pos i).le (hSt.2 i j hij)
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hd_pos j).le
    have hoff : MD.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, MD i j := by
      rw [Matrix.offDiagRowSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Real.norm_of_nonpos (hMD_ij j hij)]
    have hmar : MD.rowDomMargin i = d i * (M *ᵥ d) i := by
      rw [Matrix.rowDomMargin_def, Real.norm_of_nonneg (hMD_diag i), hoff, sub_neg_eq_add, hMD_ii]
      have hMD_sum : (∑ j ∈ Finset.univ.erase i, MD i j) =
          ∑ j ∈ Finset.univ.erase i, d i * (M i j * d j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [MD, D]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
      rw [hMD_sum, show d i * M i i * d i = d i * (M i i * d i) by ring]
      have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ d i * (M i j * d j))
        (Finset.mem_univ i)
      rw [hadd, ← Finset.mul_sum]
      rfl
    rw [hmar]
    exact mul_pos (hd_pos i) (hMd_pos i)
  have hMD_posDef : MD.PosDef := hMD_herm.posDef_of_isStrictlyRowDiagDominant hMD_diag hMD_dom
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨symmPartXY_isHermitian _ _ _, fun x hx ↦ ?_⟩
  let y : Fin (N - 1) → ℝ := fun i ↦ (d i)⁻¹ * x i
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hx
    funext i
    have hyi := congr_fun h0 i
    dsimp [y] at hyi
    have hxi : x i = d i * ((d i)⁻¹ * x i) := by
      rw [← mul_assoc, mul_inv_cancel₀ (hd_pos i).ne', one_mul]
    rw [hxi, hyi, mul_zero]; rfl
  have hDy : D *ᵥ y = x := by
    funext i
    dsimp [D, y]
    rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hd_pos i).ne', one_mul]
  have hquad : dotProduct (star x) (M *ᵥ x) = dotProduct (star y) (MD *ᵥ y) := by
    simp only [star_trivial]
    calc
      dotProduct x (M *ᵥ x)
          = dotProduct (D *ᵥ y) (M *ᵥ (D *ᵥ y)) := by rw [hDy]
      _ = dotProduct (y ᵥ* D) (M *ᵥ (D *ᵥ y)) := by
            rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
      _ = dotProduct y (D *ᵥ (M *ᵥ (D *ᵥ y))) := (Matrix.dotProduct_mulVec y D _).symm
      _ = dotProduct y ((D * M) *ᵥ (D *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct y ((D * M * D) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct y (MD *ᵥ y) := rfl
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hMD_posDef).2 hy_ne

/-- **All-`N` unconditional stability and conditioning for `paperBenchmarkPDE`.**
For every `N ≥ 2` and `dv > 0`, `X` is invertible, `Y * Xᵀ + X * Yᵀ` is positive definite,
every root of `D_N^1` and every complex eigenvalue of `W` has strictly positive real part, both
the Backward Euler and Crank–Nicolson amplification matrices are Schur stable, and
`‖(1 + W)⁻¹‖ < 1`, `(1 + W).l2CondNumber ≤ 1 + ‖W‖`, `‖(1 + W̃)⁻¹‖ < 1`,
`(1 + W̃).l2CondNumber ≤ 1 + (1 / 2) * ‖W‖`. -/
theorem paperBenchmarkPDE_all_N_stability_and_conditioning {N : ℕ} (hN : 2 ≤ N)
    {dv : ℝ} (hdv : 0 < dv) :
    let X := paperBenchmarkPDE.compactMatX N dv
    let Y := paperBenchmarkPDE.compactMatY N dv
    let W := paperBenchmarkPDE.compactMatW N dv
    let Wtilde := paperBenchmarkPDE.compactMatWTilde N dv
    IsUnit X ∧
      (symmPartXY paperBenchmarkPDE N dv).PosDef ∧
      (∀ μ : ℂ, Polynomial.eval μ (paperBenchmarkPDE.compactCharD1 N dv) = 0 → 0 < μ.re) ∧
      (∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re) ∧
      IsUnit (1 + W) ∧
      IsUnit (X + Y) ∧
      ((1 + W)⁻¹).IsSchurStable ∧
      ‖(1 + W)⁻¹‖ < 1 ∧
      (1 + W).l2CondNumber ≤ 1 + ‖W‖ ∧
      IsUnit (1 + Wtilde) ∧
      IsUnit (X + paperBenchmarkPDE.compactMatYTilde N dv) ∧
      ((1 + Wtilde)⁻¹ * (1 - Wtilde)).IsSchurStable ∧
      ‖(1 + Wtilde)⁻¹‖ < 1 ∧
      (1 + Wtilde).l2CondNumber ≤ 1 + (1 / 2 : ℝ) * ‖W‖ := by
  intro X Y W Wtilde
  have hX : IsUnit X := (paperBenchmarkPDE_compactMatX_isStrictlyRowDiagDominant hN hdv).2
  have hM : (symmPartXY paperBenchmarkPDE N dv).PosDef :=
    paperBenchmarkPDE_symmPartXY_posDef hN hdv
  have hM' : (Y * Xᵀ + X * Yᵀ).PosDef := by simpa only [symmPartXY_def] using hM
  have hc1 := l2CondNumber_one_add_le_of_posDef_symmPart paperBenchmarkPDE hN dv hX hM'
  have hc2 := l2CondNumber_one_add_compactMatWTilde_le_of_posDef_symmPart
    paperBenchmarkPDE hN dv hX hM'
  have hpos : ∀ μ : ℂ, Polynomial.eval μ (paperBenchmarkPDE.compactCharD1 N dv) = 0 → 0 < μ.re :=
    fun μ hμ ↦
      hc1.1 μ ((paperBenchmarkPDE.eval_compactCharD1_eq_zero_iff_mem_spectrum hN hX μ).mp hμ)
  have hbe := backwardEuler_compact_stability_pde paperBenchmarkPDE hN hdv.ne' hX hpos
  have hcn := crankNicolson_compact_stability_pde paperBenchmarkPDE hN hdv.ne' hX hpos
  exact ⟨hX, hM, hpos, hc1.1, hc1.2.1, hbe.2.1, hbe.2.2.2.2.1, hc1.2.2.1, hc1.2.2.2,
    hc2.2.1, hcn.2.2.1, hcn.2.2.2.2.1, hc2.2.2.1, hc2.2.2.2⟩

end Papers.arxiv_2209_02873
