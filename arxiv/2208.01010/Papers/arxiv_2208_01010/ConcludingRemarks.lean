module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicRamsey
public import Papers.arxiv_2208_01010.AsymmetricLowerBound
public import Papers.arxiv_2208_01010.CupCap
public import Papers.arxiv_2208_01010.SemiLinearUpper
public import Papers.arxiv_2208_01010.AlternatingLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks: Open Conjectures and Optimal Cup–Cap Problem

This module formalizes the remaining items of Section 4 ("Concluding remarks", `main.tex:893–940`)
of Jin and Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*
(`arXiv:2208.01010`), under standard Lean axioms inside `namespace Papers.arxiv_2208_01010`
(while Remark 3 and Theorem 20 / the `(r, 1, 1)` fixed-description lower bound live in
`OneOneOneUpper.lean` and `FixedDescRamsey.lean`):

## Main declarations

1. **Conjecture 19 (`main.tex:899–903`)**:
   - `Papers.arxiv_2208_01010.conjecture_19_s_le_three`: unconditional `s ≤ 3` base cases.
   - `Papers.arxiv_2208_01010.asymmetricSemiAlgRamsey_exponent_ge_four_thirds`,
     `Papers.arxiv_2208_01010.AsymmetricSemiAlgRamseyConjecture.exists_witness_ge_four_thirds`:
     Theorem 1 (`exists_threeUniform_witness`) forces any exponent `c` witnessing
     `AsymmetricSemiAlgRamseyConjecture` at `(4, 8, 10, 9)` to satisfy `4 / 3 ≤ c`.
2. **Conjecture 21 (`main.tex:926–931`)**:
   - `Papers.arxiv_2208_01010.two_le_towerDepth_one_of_conjecture`,
     `Papers.arxiv_2208_01010.conjecture_21_witnesses`: unconditional tower-height bounds at
     `min d D = 0` (`towerTwo 2`) and `D = 1` (`k(1) = 3` from
     `semiAlgRamsey_semiLinear_lt_towerTwo_three`), plus the lower bound `2 ≤ k 1` forced by
     Theorem 4 (`exists_pow_le_semiAlgRamsey_one_one_one`).
3. **Problem 22 (`main.tex:936–938`)**:
   - `Papers.arxiv_2208_01010.cupCapMaxGuaranteed`: the optimal cup–cap guarantee `f_q(N)`
     from Lemma 11 (`lemma:convex`), with `cupCapMaxGuaranteed_le`,
     `le_cupCapMaxGuaranteed_iff`, `cupCapMaxGuaranteed_ge_rpow_log`,
     `cupCapMaxGuaranteed_one_le`, `cupCapMaxGuaranteed_eq_of_le_two`, and the non-vacuity
     witness `cupCapWitnessMatrix`.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Conjecture 19 (`main.tex:899–903`) -/

section Conjecture19

/-- Base cases `s ≤ 3` for Conjecture 19 (`AsymmetricSemiAlgRamseyConjecture`):
`semiAlgRamsey 3 d D m s n < 2 ^ (Real.log n) ^ 2` for all sufficiently large `n`. -/
theorem conjecture_19_s_le_three {s d D m : ℕ} (hs : s ≤ 3) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (semiAlgRamsey 3 d D m s n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ (2 : ℝ)) :=
  semiAlgRamsey_lt_two_rpow_log_sq_of_le_three hs

/-- Theorem 1 (`exists_threeUniform_witness`) forces any exponent `c` witnessing
`semiAlgRamsey 3 8 10 9 4 n < 2 ^ (log n) ^ c` for all sufficiently large `n` to satisfy
`(4 : ℝ) / 3 ≤ c`. -/
theorem asymmetricSemiAlgRamsey_exponent_ge_four_thirds {c : ℝ} {n₀ : ℕ}
    (hbound : ∀ n : ℕ, n₀ ≤ n →
      (semiAlgRamsey 3 8 10 9 4 n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ c)) :
    (4 : ℝ) / 3 ≤ c := by
  by_contra! hlt
  let ε : ℝ := ((4 : ℝ) / 3 - c) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨n₁, hw⟩ := exists_threeUniform_witness ε hε
  let n : ℕ := max (max n₀ n₁) 3
  obtain ⟨N, H, hH_sa, hH_cl, hH_ind, hN_pow⟩ :=
    hw n (le_trans (le_max_right _ _) (le_max_left _ _))
  have hram : N < semiAlgRamsey 3 8 10 9 4 n :=
    lt_semiAlgRamsey_iff.mpr ⟨H, hH_sa.isSemiAlg, Nat.lt_succ_of_le hH_cl, hH_ind⟩
  have hupper := hbound n (le_trans (le_max_left _ _) (le_max_left _ _))
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max n₀ n₁) 3
  have hexp1 : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hn_ge3
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
  have hpow_lt : (Real.log (n : ℝ)) ^ c < (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε) :=
    Real.rpow_lt_rpow_of_exponent_lt hlog_gt1 (by dsimp only [ε]; linarith)
  have h2pow_lt : (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ c) <
      (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hpow_lt
  have hN_lt_R : (N : ℝ) < (semiAlgRamsey 3 8 10 9 4 n : ℝ) := by exact_mod_cast hram
  linarith [hN_pow, hN_lt_R, hupper, h2pow_lt]

/-- Assuming `AsymmetricSemiAlgRamseyConjecture`, there exists a witness at `(4, 8, 10, 9)` whose
exponent `c` necessarily satisfies `(4 : ℝ) / 3 ≤ c`. -/
theorem AsymmetricSemiAlgRamseyConjecture.exists_witness_ge_four_thirds
    (hconj : AsymmetricSemiAlgRamseyConjecture) :
    ∃ (c : ℝ) (n₀ : ℕ), (4 : ℝ) / 3 ≤ c ∧ ∀ n : ℕ, n₀ ≤ n →
      (semiAlgRamsey 3 8 10 9 4 n : ℝ) < (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ c) := by
  obtain ⟨c, _, n₀, hbound⟩ :=
    hconj 4 8 10 9 (by decide) (by decide) (by decide) (by decide)
  exact ⟨c, n₀, asymmetricSemiAlgRamsey_exponent_ge_four_thirds hbound, hbound⟩

end Conjecture19

/-! ### 2. Conjecture 21 (`main.tex:926–931`) -/

section Conjecture21

/-- Theorem 4 (`exists_pow_le_semiAlgRamsey_one_one_one` at `r = 4`) forces any tower-depth
function `k` witnessing `SemiAlgRamseyTowerDepthConjecture` to satisfy `2 ≤ k 1`. -/
theorem two_le_towerDepth_one_of_conjecture {k : ℕ → ℕ}
    (hk : ∀ r d D m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (semiAlgRamsey r d D m n n : ℝ) < Real.towerTwo (k (min d D)) ((n : ℝ) ^ c)) :
    2 ≤ k 1 := by
  by_contra! hlt
  obtain ⟨c, hc, hupper⟩ := hk 4 1 1 1
  obtain ⟨c₁, hc₁, hlower⟩ := exists_pow_le_semiAlgRamsey_one_one_one (r := 4) (by decide)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := c₁ * Real.log 2
  have hδ : 0 < δ := mul_pos hc₁ hlog2
  let m : ℕ := ⌈c⌉₊
  have hcm : c ≤ (m : ℝ) := Nat.le_ceil c
  let n : ℕ := max 2 (⌈(((m : ℝ) + 1) / δ) ^ (m + 1)⌉₊ + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlow_n := hlower n hn2
  have hpow1 : ((4 : ℕ) / 2 - 1) = 1 := by decide
  rw [hpow1, pow_one] at hlow_n
  have hup_n := hupper n
  have htw : Real.towerTwo (k (min 1 1)) ((n : ℝ) ^ c) = (n : ℝ) ^ c := by
    have hk1 : k (min 1 1) ≤ 1 := by simpa using Nat.le_of_lt_succ hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with h0 | h1
    · rw [h0, Real.towerTwo_zero]
    · rw [h1, Real.towerTwo_one]
  rw [htw] at hup_n
  have hnc_lt : (n : ℝ) ^ c < (2 : ℝ) ^ (c₁ * (n : ℝ)) := by
    have hrpow_le : (n : ℝ) ^ c ≤ (n : ℝ) ^ m := by
      rw [← Real.rpow_natCast (n : ℝ) m]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hcm
    have hn_gt_ratio : (((m : ℝ) + 1) / δ) ^ (m + 1) < (n : ℝ) := by
      have hceil_lt : (⌈(((m : ℝ) + 1) / δ) ^ (m + 1)⌉₊ : ℝ) < (n : ℝ) := by
        dsimp only [n]
        exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      exact (Nat.le_ceil _).trans_lt hceil_lt
    have hcoeff_pos : 0 < δ / ((m : ℝ) + 1) := by positivity
    have hmul_gt1 : 1 < (δ / ((m : ℝ) + 1)) ^ (m + 1) * (n : ℝ) := by
      have hpos_pow : 0 < (δ / ((m : ℝ) + 1)) ^ (m + 1) := pow_pos hcoeff_pos _
      have hmul := mul_lt_mul_of_pos_left hn_gt_ratio hpos_pow
      have hinv : (δ / ((m : ℝ) + 1)) ^ (m + 1) * (((m : ℝ) + 1) / δ) ^ (m + 1) = 1 := by
        rw [← mul_pow]
        have h1 : (δ / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / δ) = 1 := by
          field_simp [hδ.ne']
        rw [h1, one_pow]
      linarith
    have hnm_pos : 0 < (n : ℝ) ^ m := pow_pos (by linarith) m
    have hpow_lt : (n : ℝ) ^ m < ((δ / ((m : ℝ) + 1)) * (n : ℝ)) ^ (m + 1) := by
      calc (n : ℝ) ^ m = 1 * (n : ℝ) ^ m := (one_mul _).symm
        _ < ((δ / ((m : ℝ) + 1)) ^ (m + 1) * (n : ℝ)) * (n : ℝ) ^ m :=
            mul_lt_mul_of_pos_right hmul_gt1 hnm_pos
        _ = ((δ / ((m : ℝ) + 1)) * (n : ℝ)) ^ (m + 1) := by
            rw [mul_pow, pow_succ]; ring
    let y : ℝ := (δ / ((m : ℝ) + 1)) * (n : ℝ)
    have hy_nn : 0 ≤ y := by positivity
    have hy_exp : y ^ (m + 1) ≤ (2 : ℝ) ^ (c₁ * (n : ℝ)) := by
      have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have h2 : y ^ (m + 1) ≤ (Real.exp y) ^ (m + 1) := pow_le_pow_left₀ hy_nn h1 _
      have h3 : (Real.exp y) ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * y) :=
        (Real.exp_nat_mul y (m + 1)).symm
      have h4 : ((m + 1 : ℕ) : ℝ) * y = c₁ * (n : ℝ) * Real.log 2 := by
        push_cast
        dsimp only [y, δ]
        have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm0]
      have h5 : Real.exp (c₁ * (n : ℝ) * Real.log 2) = (2 : ℝ) ^ (c₁ * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      have hy_pow_le : y ^ (m + 1) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * y) := h2.trans_eq h3
      rw [h4, h5] at hy_pow_le
      exact hy_pow_le
    exact (hrpow_le.trans_lt hpow_lt).trans_le hy_exp
  exact not_lt_of_ge hlow_n (hup_n.trans hnc_lt)

/-- Combined unconditional and conditional tower-depth witnesses for Conjecture 21:
- `min d D = 0`: `semiAlgRamsey r d D m n n < towerTwo 2 (n ^ 1)`;
- `D = 1`: `semiAlgRamsey r d 1 m n n < towerTwo 3 (n ^ c)` (`k(1) = 3`);
- Conditional lower bound: any witness `k` of `SemiAlgRamseyTowerDepthConjecture` satisfies
  `2 ≤ k 1`. -/
theorem conjecture_21_witnesses :
    (∀ r d D m n : ℕ, min d D = 0 →
      (semiAlgRamsey r d D m n n : ℝ) < Real.towerTwo 2 ((n : ℝ) ^ (1 : ℝ))) ∧
    (∀ r d m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (semiAlgRamsey r d 1 m n n : ℝ) < Real.towerTwo 3 ((n : ℝ) ^ c)) ∧
    (∀ k : ℕ → ℕ,
      (∀ r d D m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        (semiAlgRamsey r d D m n n : ℝ) < Real.towerTwo (k (min d D)) ((n : ℝ) ^ c)) →
      2 ≤ k 1) :=
  ⟨fun r d D m n hmin ↦ (semiAlgRamsey_le_of_min_eq_zero (r := r) (m := m) hmin n).2,
   fun r d m ↦ by
     obtain ⟨c, hc, h⟩ := semiAlgRamsey_semiLinear_lt_towerTwo_three r m
     exact ⟨c, hc, fun n ↦ h d n⟩,
   fun _ hk ↦ two_le_towerDepth_one_of_conjecture hk⟩

end Conjecture21

/-! ### 3. Problem 22: Optimal Cup–Cap Guarantee `f_q(N)` (`main.tex:936–938`) -/

section Problem22

/-- The optimal cup–cap threshold function `f_q(N)` from Problem 22 (`main.tex:936–938`):
the largest `N' : ℕ` such that every `q × N` real matrix with no repeated elements in any row
contains a `q × N'` cupcap column submatrix. -/
noncomputable def cupCapMaxGuaranteed (q N : ℕ) : ℕ :=
  sSup {N' : ℕ | N' ≤ N ∧ ∀ M : Matrix (Fin q) (Fin N) ℝ,
    (∀ i : Fin q, Function.Injective (M i)) →
    ∃ ι : Fin N' ↪o Fin N, IsCupCapMatrix (M.submatrix id ι)}

private def cupCapAdmissible (q N : ℕ) : Set ℕ :=
  {N' : ℕ | N' ≤ N ∧ ∀ M : Matrix (Fin q) (Fin N) ℝ,
    (∀ i : Fin q, Function.Injective (M i)) →
    ∃ ι : Fin N' ↪o Fin N, IsCupCapMatrix (M.submatrix id ι)}

private lemma zero_mem_cupCapAdmissible (q N : ℕ) : 0 ∈ cupCapAdmissible q N := by
  refine ⟨Nat.zero_le N, fun M _ ↦ ?_⟩
  let ι : Fin 0 ↪o Fin N := ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun {a} ↦ Fin.elim0 a⟩
  refine ⟨ι, isCupCapMatrix_of_isRowMonotone_of_le_two (by decide) ?_⟩
  intro i
  exact Matrix.isRowMonotone_of_subsingleton (M.submatrix id ι) i

private lemma bddAbove_cupCapAdmissible (q N : ℕ) : BddAbove (cupCapAdmissible q N) :=
  ⟨N, fun _ h ↦ h.1⟩

/-- Upper bound `cupCapMaxGuaranteed q N ≤ N`. -/
theorem cupCapMaxGuaranteed_le (q N : ℕ) : cupCapMaxGuaranteed q N ≤ N :=
  csSup_le ⟨0, zero_mem_cupCapAdmissible q N⟩ fun _ h ↦ h.1

/-- Characterization of `N' ≤ cupCapMaxGuaranteed q N`. -/
theorem le_cupCapMaxGuaranteed_iff {q N N' : ℕ} :
    N' ≤ cupCapMaxGuaranteed q N ↔
      N' ≤ N ∧ ∀ M : Matrix (Fin q) (Fin N) ℝ,
        (∀ i : Fin q, Function.Injective (M i)) →
        ∃ ι : Fin N' ↪o Fin N, IsCupCapMatrix (M.submatrix id ι) := by
  constructor
  · intro hle
    have hmem : cupCapMaxGuaranteed q N ∈ cupCapAdmissible q N :=
      Nat.sSup_mem ⟨0, zero_mem_cupCapAdmissible q N⟩ (bddAbove_cupCapAdmissible q N)
    refine ⟨hle.trans hmem.1, fun M hM ↦ ?_⟩
    obtain ⟨ι, hι⟩ := hmem.2 M hM
    exact ⟨(Fin.castLEOrderEmb hle).trans ι,
      hι.submatrix_id_orderEmbedding (Fin.castLEOrderEmb hle)⟩
  · intro h
    exact le_csSup (bddAbove_cupCapAdmissible q N) h

/-- Lemma 11 (`exists_cupCap_submatrix`) implies `cupCapMaxGuaranteed q N ≥ c * (log N) ^ (1 / q)`
for every `1 ≤ q` and `1 ≤ N`. -/
theorem cupCapMaxGuaranteed_ge_rpow_log (q : ℕ) (hq : 1 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N →
      c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤ (cupCapMaxGuaranteed q N : ℝ) := by
  obtain ⟨c, hc, hcc⟩ := exists_cupCap_submatrix q hq
  refine ⟨c, hc, fun N hN ↦ ?_⟩
  let K : ℕ := ⌈c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ))⌉₊
  have hK_real : c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
  suffices hK_le : K ≤ cupCapMaxGuaranteed q N by exact hK_real.trans (Nat.cast_le.mpr hK_le)
  rw [le_cupCapMaxGuaranteed_iff]
  have hK_le_N : K ≤ N := by
    let M₀ : Matrix (Fin q) (Fin N) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ)
    have hM₀_inj : ∀ i : Fin q, Function.Injective (M₀ i) := fun _ a b hab ↦ by
      have : (a.1 : ℝ) = (b.1 : ℝ) := hab
      exact Fin.ext (by exact_mod_cast this)
    obtain ⟨N', ι', hN'_ge, _⟩ := hcc N hN M₀ hM₀_inj
    have hK_le_N' : K ≤ N' := Nat.ceil_le.mpr hN'_ge
    have hN'_le_N : N' ≤ N := by simpa using Fintype.card_le_of_injective ι' ι'.injective
    exact hK_le_N'.trans hN'_le_N
  refine ⟨hK_le_N, fun M hM ↦ ?_⟩
  obtain ⟨N', ι', hN'_ge, hι'⟩ := hcc N hN M hM
  have hK_le_N' : K ≤ N' := Nat.ceil_le.mpr hN'_ge
  exact ⟨(Fin.castLEOrderEmb hK_le_N').trans ι',
    hι'.submatrix_id_orderEmbedding (Fin.castLEOrderEmb hK_le_N')⟩

/-- At `q = 1`, `cupCap_one_sharpness` implies `cupCapMaxGuaranteed 1 N ≤ Nat.log 2 N + 2`. -/
theorem cupCapMaxGuaranteed_one_le (N : ℕ) :
    cupCapMaxGuaranteed 1 N ≤ Nat.log 2 N + 2 := by
  have hmem : cupCapMaxGuaranteed 1 N ≤ N ∧ ∀ M : Matrix (Fin 1) (Fin N) ℝ,
      (∀ i : Fin 1, Function.Injective (M i)) →
      ∃ ι : Fin (cupCapMaxGuaranteed 1 N) ↪o Fin N, IsCupCapMatrix (M.submatrix id ι) :=
    le_cupCapMaxGuaranteed_iff.mp le_rfl
  obtain ⟨hinj, hsharp⟩ := cupCap_one_sharpness N
  let M : Matrix (Fin 1) (Fin N) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ) + 1
  obtain ⟨ι, hι⟩ := hmem.2 M hinj
  exact hsharp (cupCapMaxGuaranteed 1 N) ι hι

/-- For `N ≤ 2`, every row-injective `q × N` matrix is itself cupcap, so
`cupCapMaxGuaranteed q N = N`. -/
theorem cupCapMaxGuaranteed_eq_of_le_two (q : ℕ) {N : ℕ} (hN : N ≤ 2) :
    cupCapMaxGuaranteed q N = N := by
  refine le_antisymm (cupCapMaxGuaranteed_le q N) ?_
  rw [le_cupCapMaxGuaranteed_iff]
  refine ⟨le_rfl, fun M hM ↦ ⟨⟨⟨id, fun _ _ h ↦ h⟩, Iff.rfl⟩,
    isCupCapMatrix_of_isRowMonotone_of_le_two hN (isRowMonotone_of_le_two hN hM)⟩⟩

/-- Non-vacuity witness for Problem 22: `cupCapWitnessMatrix` is a `2 × 4` cupcap matrix. -/
theorem problem_22_witness : IsCupCapMatrix cupCapWitnessMatrix :=
  isCupCapMatrix_cupCapWitnessMatrix

end Problem22

end Papers.arxiv_2208_01010
