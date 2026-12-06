module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.CompleteLCA
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Density
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Randomness via `k`-Wise Independent Polynomial Hashing and Theorem 1.1

Formalizes the bounded-randomness transformation (`main.tex:205,574`) and **Theorem 1.1**
(`main.tex:205-206`):

* **Explicit polynomial complexity bounds** (`stdLocalConfig`, `polyDegExp`): proves that for
  `stdLocalConfig Δ`, `nearMISQueryBound`, `nearMISStepBound`, `completeMISQueryFactor`, and
  `completeMISStepFactor` are bounded polynomially in `Δ + 2` for an explicit universal constant
  exponent `mainPolyExp` independent of `G`, `Δ`, `n`, `c`, `ε`.
* **LCA query-tree invariance under `D`-wise independence**
  (`prob_eval_eq_of_isKWiseIndependentHash`): any adaptive `LCAQueryTree` making at most `D`
  random-tape queries has the exact same output distribution under any
  `Cslib.Probability.IsKWiseIndependentHash D h` as under the full uniform random tape
  `tapePMF V cfg`.
* **Polynomial hash over `GF(2^m)`** (`polyHashRaw`, `polyHashTape`,
  `isKWiseIndependentHash_polyHashRaw`): instantiated from
  `Cslib.Probability.isKWiseIndependentHash_polynomialHash` over `GaloisField 2 m`, indexed by a
  uniform bitstring `Fin (D * m) → Bool` of length `poly(Δ, log n)`.
* **Theorem 1.1 (`theorem_1_1_main`, `main.tex:205-206`)**: combines `theorem_2_16_complete_lca`
  (full randomness: deterministic MIS, exact operational faithfulness, `poly(Δ)` expected queries &
  steps, `poly(Δ) log(1/ε)` queries / `poly(Δ) log²(1/ε)` steps per-vertex `ε`-bound,
  `poly(Δ) log n` queries / `poly(Δ) log² n` steps w.h.p.) with the bounded-randomness MIS LCA
  using `poly(Δ, log n)` uniform random bits.
* **Unconditional non-degenerate witness** (`theorem_1_1_nonvacuous_cycle4`) on the 4-cycle `C₄`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. Canonical Configuration and Explicit `poly(Δ)` Bounds -/

section PolyBounds

/-- Canonical LOCAL configuration for graphs of maximum degree at most `Δ`:
`K = threshKConst = 220` and `T = localRoundsConst * (⌈log₂(Δ + 2)⌉ + 1)`. -/
@[expose] def stdLocalConfig (Δ : ℕ) : LocalConfig where
  maxDeg := Δ
  threshK := threshKConst
  rounds := localRoundsConst * (Nat.clog 2 (Δ + 2) + 1)

theorem stdLocalConfig_maxDeg (Δ : ℕ) : (stdLocalConfig Δ).maxDeg = Δ := rfl

theorem stdLocalConfig_threshK (Δ : ℕ) : (stdLocalConfig Δ).threshK = threshKConst := rfl

theorem stdLocalConfig_rounds (Δ : ℕ) :
    (stdLocalConfig Δ).rounds = localRoundsConst * (Nat.clog 2 (Δ + 2) + 1) := rfl

/-- Universal constant exponent bounding `nearMISQueryBound (stdLocalConfig Δ)` by
`(Δ + 2) ^ polyDegExp` (completely independent of `G`, `Δ`, `n`, `c`, `ε`). -/
def polyDegExp : ℕ :=
  160 * localRoundsConst + 100

theorem two_pow_clog_add_one_le (Δ : ℕ) :
    2 ^ (Nat.clog 2 (Δ + 2) + 1) ≤ (Δ + 2) ^ 3 := by
  have h1 : 1 < Δ + 2 := by omega
  have hpos : 1 ≤ Nat.clog 2 (Δ + 2) := Nat.clog_pos (by decide) h1
  have hpred : 2 ^ (Nat.clog 2 (Δ + 2) - 1) < Δ + 2 :=
    Nat.pow_pred_clog_lt_self 2 h1
  have hpow : 2 ^ (Nat.clog 2 (Δ + 2) + 1) = 4 * 2 ^ (Nat.clog 2 (Δ + 2) - 1) := by
    have hsplit : Nat.clog 2 (Δ + 2) + 1 = (Nat.clog 2 (Δ + 2) - 1) + 2 := by omega
    rw [hsplit, pow_add]
    ring
  have h4 : 4 ≤ (Δ + 2) ^ 2 := by nlinarith
  calc 2 ^ (Nat.clog 2 (Δ + 2) + 1)
      = 4 * 2 ^ (Nat.clog 2 (Δ + 2) - 1) := hpow
    _ ≤ 4 * (Δ + 2) := Nat.mul_le_mul_left 4 (Nat.le_of_lt hpred)
    _ ≤ (Δ + 2) ^ 2 * (Δ + 2) := Nat.mul_le_mul_right (Δ + 2) h4
    _ = (Δ + 2) ^ 3 := by ring

theorem clog_add_two_le (Δ : ℕ) : Nat.clog 2 (Δ + 2) ≤ Δ + 2 := by
  have h1 : 1 < Δ + 2 := by omega
  have hpred : 2 ^ (Nat.clog 2 (Δ + 2) - 1) < Δ + 2 :=
    Nat.pow_pred_clog_lt_self 2 h1
  have hlin : Nat.clog 2 (Δ + 2) - 1 < 2 ^ (Nat.clog 2 (Δ + 2) - 1) :=
    Nat.lt_two_pow_self
  omega

theorem nearMISQueryBound_stdLocalConfig_le (Δ : ℕ) :
    nearMISQueryBound (stdLocalConfig Δ) ≤ (Δ + 2) ^ polyDegExp := by
  have hbase : lcaBranchBase (stdLocalConfig Δ) ≤ 2 ^ 53 := by
    rw [lcaBranchBase_eq, stdLocalConfig_threshK, threshKConst_eq]
    norm_num
  have hbranch :
      lcaBranchBase (stdLocalConfig Δ) ^ (stdLocalConfig Δ).rounds ≤
        (Δ + 2) ^ (159 * localRoundsConst) := by
    rw [stdLocalConfig_rounds]
    calc lcaBranchBase (stdLocalConfig Δ) ^ (localRoundsConst * (Nat.clog 2 (Δ + 2) + 1))
        ≤ (2 ^ 53) ^ (localRoundsConst * (Nat.clog 2 (Δ + 2) + 1)) :=
          Nat.pow_le_pow_left hbase _
      _ = (2 ^ (Nat.clog 2 (Δ + 2) + 1)) ^ (53 * localRoundsConst) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ ((Δ + 2) ^ 3) ^ (53 * localRoundsConst) :=
          Nat.pow_le_pow_left (two_pow_clog_add_one_le Δ) _
      _ = (Δ + 2) ^ (159 * localRoundsConst) := by
          rw [← pow_mul]
          congr 1
          ring
  have hrounds : (stdLocalConfig Δ).rounds + 1 ≤ 3 * localRoundsConst * (Δ + 2) := by
    rw [stdLocalConfig_rounds]
    have hc := clog_add_two_le Δ
    have hLpos : 1 ≤ localRoundsConst := by rw [localRoundsConst_eq]; norm_num
    nlinarith
  have h3L : 3 * localRoundsConst ≤ (Δ + 2) ^ 61 := by
    have hconst : 3 * localRoundsConst ≤ 2 ^ 61 := by
      rw [localRoundsConst_eq]
      norm_num
    exact hconst.trans (Nat.pow_le_pow_left (by omega) 61)
  have hpre : (Δ + 2) * (Δ + 1) * ((stdLocalConfig Δ).rounds + 1) ≤ (Δ + 2) ^ 64 := by
    calc (Δ + 2) * (Δ + 1) * ((stdLocalConfig Δ).rounds + 1)
        ≤ (Δ + 2) * (Δ + 2) * (3 * localRoundsConst * (Δ + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hrounds
      _ ≤ (Δ + 2) * (Δ + 2) * ((Δ + 2) ^ 61 * (Δ + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3L)
      _ = (Δ + 2) ^ 64 := by ring
  rw [nearMISQueryBound_eq, stdLocalConfig_maxDeg]
  calc (Δ + 2) * (Δ + 1) * ((stdLocalConfig Δ).rounds + 1) *
        lcaBranchBase (stdLocalConfig Δ) ^ (stdLocalConfig Δ).rounds
      ≤ (Δ + 2) ^ 64 * (Δ + 2) ^ (159 * localRoundsConst) :=
        Nat.mul_le_mul hpre hbranch
    _ = (Δ + 2) ^ (159 * localRoundsConst + 64) := by rw [← pow_add]; congr 1; ring
    _ ≤ (Δ + 2) ^ polyDegExp := by
        refine Nat.pow_le_pow_right (by omega) ?_
        unfold polyDegExp
        omega

theorem completeMISQueryFactor_stdLocalConfig_le (Δ : ℕ) :
    completeMISQueryFactor (stdLocalConfig Δ) ≤ (Δ + 2) ^ (polyDegExp + 2) := by
  rw [completeMISQueryFactor_eq, stdLocalConfig_maxDeg]
  have hq := nearMISQueryBound_stdLocalConfig_le Δ
  have h1 : nearMISQueryBound (stdLocalConfig Δ) + 1 ≤ (Δ + 2) ^ (polyDegExp + 1) := by
    have hpow : 1 ≤ (Δ + 2) ^ polyDegExp := Nat.one_le_pow _ _ (by omega)
    calc nearMISQueryBound (stdLocalConfig Δ) + 1
        ≤ (Δ + 2) ^ polyDegExp + (Δ + 2) ^ polyDegExp := Nat.add_le_add hq hpow
      _ = 2 * (Δ + 2) ^ polyDegExp := by ring
      _ ≤ (Δ + 2) * (Δ + 2) ^ polyDegExp := Nat.mul_le_mul_right _ (by omega)
      _ = (Δ + 2) ^ (polyDegExp + 1) := by ring
  calc (Δ + 1) * (nearMISQueryBound (stdLocalConfig Δ) + 1)
      ≤ (Δ + 2) * (Δ + 2) ^ (polyDegExp + 1) := Nat.mul_le_mul (by omega) h1
    _ = (Δ + 2) ^ (polyDegExp + 2) := by ring

theorem query_with_shattering_stdLocalConfig_le (Δ m : ℕ) :
    (m * (Δ + 1) ^ 4 + 1) * completeMISQueryFactor (stdLocalConfig Δ) ≤
      (m + 1) * (Δ + 2) ^ (polyDegExp + 7) := by
  have hF := completeMISQueryFactor_stdLocalConfig_le Δ
  have h1 : m * (Δ + 1) ^ 4 + 1 ≤ (m + 1) * (Δ + 2) ^ 5 := by
    have hpow : (Δ + 1) ^ 4 ≤ (Δ + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hge1 : 1 ≤ (Δ + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h45 : (Δ + 2) ^ 4 ≤ (Δ + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc m * (Δ + 1) ^ 4 + 1
        ≤ m * (Δ + 2) ^ 4 + (Δ + 2) ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left m hpow) hge1
      _ = (m + 1) * (Δ + 2) ^ 4 := by ring
      _ ≤ (m + 1) * (Δ + 2) ^ 5 := Nat.mul_le_mul_left (m + 1) h45
  calc (m * (Δ + 1) ^ 4 + 1) * completeMISQueryFactor (stdLocalConfig Δ)
      ≤ ((m + 1) * (Δ + 2) ^ 5) * (Δ + 2) ^ (polyDegExp + 2) := Nat.mul_le_mul h1 hF
    _ = (m + 1) * (Δ + 2) ^ (polyDegExp + 7) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega

theorem nearMISStepBound_stdLocalConfig_le (Δ : ℕ) :
    nearMISStepBound (stdLocalConfig Δ) ≤ (Δ + 2) ^ polyDegExp := by
  have hbase : lcaBranchBase (stdLocalConfig Δ) ≤ 2 ^ 53 := by
    rw [lcaBranchBase_eq, stdLocalConfig_threshK, threshKConst_eq]
    norm_num
  have hbranch :
      lcaBranchBase (stdLocalConfig Δ) ^ (stdLocalConfig Δ).rounds ≤
        (Δ + 2) ^ (159 * localRoundsConst) := by
    rw [stdLocalConfig_rounds]
    calc lcaBranchBase (stdLocalConfig Δ) ^ (localRoundsConst * (Nat.clog 2 (Δ + 2) + 1))
        ≤ (2 ^ 53) ^ (localRoundsConst * (Nat.clog 2 (Δ + 2) + 1)) :=
          Nat.pow_le_pow_left hbase _
      _ = (2 ^ (Nat.clog 2 (Δ + 2) + 1)) ^ (53 * localRoundsConst) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ ((Δ + 2) ^ 3) ^ (53 * localRoundsConst) :=
          Nat.pow_le_pow_left (two_pow_clog_add_one_le Δ) _
      _ = (Δ + 2) ^ (159 * localRoundsConst) := by
          rw [← pow_mul]
          congr 1
          ring
  have hc0 : Nat.clog 2 Δ ≤ Δ + 2 :=
    (Nat.clog_mono_right 2 (by omega : Δ ≤ Δ + 2)).trans (clog_add_two_le Δ)
  have hLpos : 1 ≤ localRoundsConst := by rw [localRoundsConst_eq]; norm_num
  have hrounds : (stdLocalConfig Δ).rounds + 1 ≤ 3 * localRoundsConst * (Δ + 2) := by
    rw [stdLocalConfig_rounds]
    have hc := clog_add_two_le Δ
    nlinarith
  have h3L : 3 * localRoundsConst ≤ (Δ + 2) ^ 61 := by
    have hconst : 3 * localRoundsConst ≤ 2 ^ 61 := by
      rw [localRoundsConst_eq]
      norm_num
    exact hconst.trans (Nat.pow_le_pow_left (by omega) 61)
  have hpre : (Δ + 2) * (Δ + 1) * ((stdLocalConfig Δ).rounds + 1) ≤ (Δ + 2) ^ 64 := by
    calc (Δ + 2) * (Δ + 1) * ((stdLocalConfig Δ).rounds + 1)
        ≤ (Δ + 2) * (Δ + 2) * (3 * localRoundsConst * (Δ + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hrounds
      _ ≤ (Δ + 2) * (Δ + 2) * ((Δ + 2) ^ 61 * (Δ + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3L)
      _ = (Δ + 2) ^ 64 := by ring
  have hpb : (stdLocalConfig Δ).precBits + (stdLocalConfig Δ).rounds + 12 ≤ (Δ + 2) ^ 63 := by
    rw [(stdLocalConfig Δ).precBits_eq, (stdLocalConfig Δ).initShift_eq, stdLocalConfig_maxDeg]
    have h7L : 7 * localRoundsConst + 13 ≤ (Δ + 2) ^ 62 := by
      have hconst : 7 * localRoundsConst + 13 ≤ 2 ^ 62 := by
        rw [localRoundsConst_eq]
        norm_num
      exact hconst.trans (Nat.pow_le_pow_left (by omega) 62)
    have hlin : Nat.clog 2 Δ + 1 + 2 * (stdLocalConfig Δ).rounds + 12 ≤
        (7 * localRoundsConst + 13) * (Δ + 2) := by
      nlinarith
    exact calc Nat.clog 2 Δ + 1 + (stdLocalConfig Δ).rounds + (stdLocalConfig Δ).rounds + 12
        ≤ (7 * localRoundsConst + 13) * (Δ + 2) := by linarith [hlin]
      _ ≤ (Δ + 2) ^ 62 * (Δ + 2) := Nat.mul_le_mul_right _ h7L
      _ = (Δ + 2) ^ 63 := by ring
  have hL27 : 27 ≤ localRoundsConst := by rw [localRoundsConst_eq]; norm_num
  rw [nearMISStepBound_eq, stdLocalConfig_maxDeg]
  calc (Δ + 2) * (Δ + 1) * ((stdLocalConfig Δ).rounds + 1) *
        ((stdLocalConfig Δ).precBits + (stdLocalConfig Δ).rounds + 12) *
        lcaBranchBase (stdLocalConfig Δ) ^ (stdLocalConfig Δ).rounds
      ≤ ((Δ + 2) ^ 64 * (Δ + 2) ^ 63) * (Δ + 2) ^ (159 * localRoundsConst) :=
        Nat.mul_le_mul (Nat.mul_le_mul hpre hpb) hbranch
    _ = (Δ + 2) ^ (159 * localRoundsConst + 127) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ (Δ + 2) ^ polyDegExp := by
        refine Nat.pow_le_pow_right (by omega) ?_
        unfold polyDegExp
        omega

theorem completeMISStepFactor_stdLocalConfig_le (Δ : ℕ) :
    completeMISStepFactor (stdLocalConfig Δ) ≤ (Δ + 2) ^ (polyDegExp + 4) := by
  rw [completeMISStepFactor_eq, stdLocalConfig_maxDeg]
  have hs := nearMISStepBound_stdLocalConfig_le Δ
  have hpow : 1 ≤ (Δ + 2) ^ polyDegExp := Nat.one_le_pow _ _ (by omega)
  have h6 : 6 ≤ (Δ + 2) ^ 3 :=
    (show 6 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_left (by omega) 3)
  have h1 : nearMISStepBound (stdLocalConfig Δ) + 5 ≤ (Δ + 2) ^ (polyDegExp + 3) := by
    calc nearMISStepBound (stdLocalConfig Δ) + 5
        ≤ (Δ + 2) ^ polyDegExp + 5 * (Δ + 2) ^ polyDegExp :=
          Nat.add_le_add hs (Nat.le_mul_of_pos_right 5 hpow)
      _ = 6 * (Δ + 2) ^ polyDegExp := by ring
      _ ≤ (Δ + 2) ^ 3 * (Δ + 2) ^ polyDegExp := Nat.mul_le_mul_right _ h6
      _ = (Δ + 2) ^ (polyDegExp + 3) := by ring
  calc (Δ + 2) * (nearMISStepBound (stdLocalConfig Δ) + 5)
      ≤ (Δ + 2) * (Δ + 2) ^ (polyDegExp + 3) := Nat.mul_le_mul_left _ h1
    _ = (Δ + 2) ^ (polyDegExp + 4) := by ring

theorem steps_with_shattering_stdLocalConfig_le (Δ m : ℕ) :
    (m * (Δ + 1) ^ 4 + 1) ^ 2 * completeMISStepFactor (stdLocalConfig Δ) ≤
      (m + 1) ^ 2 * (Δ + 2) ^ (polyDegExp + 14) := by
  have hF := completeMISStepFactor_stdLocalConfig_le Δ
  have h1 : m * (Δ + 1) ^ 4 + 1 ≤ (m + 1) * (Δ + 2) ^ 5 := by
    have hpow : (Δ + 1) ^ 4 ≤ (Δ + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hge1 : 1 ≤ (Δ + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h45 : (Δ + 2) ^ 4 ≤ (Δ + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc m * (Δ + 1) ^ 4 + 1
        ≤ m * (Δ + 2) ^ 4 + (Δ + 2) ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left m hpow) hge1
      _ = (m + 1) * (Δ + 2) ^ 4 := by ring
      _ ≤ (m + 1) * (Δ + 2) ^ 5 := Nat.mul_le_mul_left (m + 1) h45
  have h1sq : (m * (Δ + 1) ^ 4 + 1) ^ 2 ≤ (m + 1) ^ 2 * (Δ + 2) ^ 10 := by
    calc (m * (Δ + 1) ^ 4 + 1) ^ 2
        ≤ ((m + 1) * (Δ + 2) ^ 5) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (m + 1) ^ 2 * (Δ + 2) ^ 10 := by ring
  calc (m * (Δ + 1) ^ 4 + 1) ^ 2 * completeMISStepFactor (stdLocalConfig Δ)
      ≤ ((m + 1) ^ 2 * (Δ + 2) ^ 10) * (Δ + 2) ^ (polyDegExp + 4) := Nat.mul_le_mul h1sq hF
    _ = (m + 1) ^ 2 * (Δ + 2) ^ (polyDegExp + 14) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega

end PolyBounds

/-! ### 2. LCA Query-Tree Invariance Under `D`-Wise Independent Hash Families -/

section KWiseInvariance

/-- Convert a hash family `h : ι → (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)` into a map from
seeds `ι` to `RandTape V cfg`. -/
def hashTapeOf {ι V : Type*} {cfg : LocalConfig}
    (h : ι → (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)) (s : ι) : RandTape V cfg :=
  fun u r => h s (u, r)

/-- Induced distribution on `RandTape V cfg` when drawing the seed `s : ι` uniformly at random. -/
noncomputable def hashTapePMF {ι V : Type*} [Fintype ι] (hne : Nonempty ι) {cfg : LocalConfig}
    (h : ι → (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)) : PMF (RandTape V cfg) :=
  (@Cslib.Probability.PMF.uniformOfFintype ι _ hne).map (hashTapeOf h)

private theorem prob_uniformOfFintype_eq_dens {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    prob (Cslib.Probability.PMF.uniformOfFintype α) {a | P a} =
      (Finset.dens {a : α | P a} : ℝ) := by
  rw [prob_eq_expect_ite, expect_eq_sum]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.nnratCast_dens, Set.mem_ofPred_eq]
  rw [← Finset.mul_sum, Finset.sum_boole, inv_mul_eq_div]

private theorem filter_queryRand_of_mem {ι V O : Type*} [Fintype ι] [DecidableEq O]
    {Δ T B : ℕ} (h : ι → (V × Fin T) → Fin (2 ^ B)) (adj : V → Fin Δ → Option V)
    (u : V) (r : Fin T) (k : Fin (2 ^ B) → LCAQueryTree V Δ T B O) (o : O)
    (S : Finset (V × Fin T)) (y : S → Fin (2 ^ B)) (hmem : (u, r) ∈ S) :
    ({i : ι | S.restrict (h i) = y ∧
      (LCAQueryTree.queryRand u r k).eval adj (Function.curry (h i)) = o} : Finset ι) =
    ({i : ι | S.restrict (h i) = y ∧
      (k (y ⟨(u, r), hmem⟩)).eval adj (Function.curry (h i)) = o} : Finset ι) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LCAQueryTree.eval_queryRand]
  constructor <;> rintro ⟨hres, hev⟩
  · have hub : h i (u, r) = y ⟨(u, r), hmem⟩ := congrFun hres ⟨(u, r), hmem⟩
    exact ⟨hres, by simpa [Function.curry, hub] using hev⟩
  · have hub : h i (u, r) = y ⟨(u, r), hmem⟩ := congrFun hres ⟨(u, r), hmem⟩
    exact ⟨hres, by simpa [Function.curry, hub] using hev⟩

private theorem dens_queryRand_of_notMem {ι V O : Type*} [Fintype ι] [DecidableEq V] [DecidableEq O]
    {Δ T B : ℕ} (h : ι → (V × Fin T) → Fin (2 ^ B)) (adj : V → Fin Δ → Option V)
    (u : V) (r : Fin T) (k : Fin (2 ^ B) → LCAQueryTree V Δ T B O) (o : O)
    (S : Finset (V × Fin T)) (y : S → Fin (2 ^ B)) (hmem : (u, r) ∉ S) :
    let S' : Finset (V × Fin T) := insert (u, r) S
    let extY : Fin (2 ^ B) → S' → Fin (2 ^ B) := fun b p =>
      if hp : p.1 = (u, r) then b else y ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left hp⟩
    Finset.dens {i : ι | S.restrict (h i) = y ∧
      (LCAQueryTree.queryRand u r k).eval adj (Function.curry (h i)) = o} =
    ∑ b : Fin (2 ^ B), Finset.dens {i : ι | S'.restrict (h i) = extY b ∧
      (k b).eval adj (Function.curry (h i)) = o} := by
  classical
  intro S' extY
  have hbi :
      ({i : ι | S.restrict (h i) = y ∧
        (LCAQueryTree.queryRand u r k).eval adj (Function.curry (h i)) = o} : Finset ι) =
      Finset.univ.biUnion fun b : Fin (2 ^ B) =>
        ({i : ι | S'.restrict (h i) = extY b ∧
          (k b).eval adj (Function.curry (h i)) = o} : Finset ι) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      LCAQueryTree.eval_queryRand]
    constructor
    · rintro ⟨hres, hev⟩
      refine ⟨h i (u, r), ?_, hev⟩
      funext ⟨p, hp⟩
      dsimp only [Finset.restrict, extY]
      split_ifs with hpu
      · rw [hpu]
      · exact congrFun hres ⟨p, (Finset.mem_insert.mp hp).resolve_left hpu⟩
    · rintro ⟨b, hres', hev⟩
      have hub : h i (u, r) = b := by
        have := congrFun hres' ⟨(u, r), Finset.mem_insert_self _ _⟩
        simpa [Finset.restrict, extY] using this
      refine ⟨?_, by simpa [Function.curry, hub] using hev⟩
      funext ⟨p, hp⟩
      have hne : p ≠ (u, r) := fun heq => hmem (heq ▸ hp)
      have := congrFun hres' ⟨p, Finset.mem_insert_of_mem hp⟩
      simpa [Finset.restrict, extY, hne] using this
  have hdisj :
      ((Finset.univ : Finset (Fin (2 ^ B))) : Set (Fin (2 ^ B))).PairwiseDisjoint
        (fun b => ({i : ι | S'.restrict (h i) = extY b ∧
          (k b).eval adj (Function.curry (h i)) = o} : Finset ι)) := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_filter] at hi₁ hi₂
    have h1 : h i (u, r) = b₁ := by
      have := congrFun hi₁.2.1 ⟨(u, r), Finset.mem_insert_self _ _⟩
      simpa [Finset.restrict, extY] using this
    have h2 : h i (u, r) = b₂ := by
      have := congrFun hi₂.2.1 ⟨(u, r), Finset.mem_insert_self _ _⟩
      simpa [Finset.restrict, extY] using this
    exact hne (h1.symm.trans h2)
  rw [hbi, Finset.dens_eq_card_div_card, Finset.card_biUnion hdisj, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => (Finset.dens_eq_card_div_card _).symm

private theorem dens_eval_eq_of_isKWiseIndependentHash
    {ι₁ ι₂ V O : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq O]
    {Δ T B D : ℕ}
    {h₁ : ι₁ → (V × Fin T) → Fin (2 ^ B)} {h₂ : ι₂ → (V × Fin T) → Fin (2 ^ B)}
    (hh₁ : Cslib.Probability.IsKWiseIndependentHash D h₁)
    (hh₂ : Cslib.Probability.IsKWiseIndependentHash D h₂)
    (adj : V → Fin Δ → Option V) (o : O) :
    ∀ (t : LCAQueryTree V Δ T B O) (S : Finset (V × Fin T)) (y : S → Fin (2 ^ B)),
      (∀ ρ : V → Fin T → Fin (2 ^ B),
        (∀ p : S, ρ p.1.1 p.1.2 = y p) → t.randQueries adj ρ + S.card ≤ D) →
      Finset.dens {i : ι₁ | S.restrict (h₁ i) = y ∧ t.eval adj (Function.curry (h₁ i)) = o} =
      Finset.dens {i : ι₂ | S.restrict (h₂ i) = y ∧ t.eval adj (Function.curry (h₂ i)) = o} := by
  classical
  intro t
  induction t with
  | ret a =>
    intro S y hD
    have hS : S.card ≤ D := by
      let ρ₀ : V → Fin T → Fin (2 ^ B) := fun u r =>
        if h : (u, r) ∈ S then y ⟨(u, r), h⟩ else ⟨0, Nat.pow_pos (by decide)⟩
      have hagree : ∀ p : S, ρ₀ p.1.1 p.1.2 = y p := fun p => by
        simp [ρ₀, p.2]
      have := hD ρ₀ hagree
      simp only [LCAQueryTree.randQueries_ret, zero_add] at this
      exact this
    by_cases hao : a = o
    · subst hao
      simp only [LCAQueryTree.eval_ret, and_true]
      rw [hh₁.dens_filter_restrict_eq hS y, hh₂.dens_filter_restrict_eq hS y]
    · simp only [LCAQueryTree.eval_ret, hao, and_false, Finset.filter_false, Finset.dens_empty]
  | step c k ih =>
    intro S y hD
    simp only [LCAQueryTree.eval_step]
    exact ih S y fun ρ hagree => by
      simpa only [LCAQueryTree.randQueries_step] using hD ρ hagree
  | queryAdj u j k ih =>
    intro S y hD
    simp only [LCAQueryTree.eval_queryAdj]
    exact ih (adj u j) S y fun ρ hagree => by
      simpa only [LCAQueryTree.randQueries_queryAdj] using hD ρ hagree
  | queryRand u r k ih =>
    intro S y hD
    by_cases hmem : (u, r) ∈ S
    · set b : Fin (2 ^ B) := y ⟨(u, r), hmem⟩
      rw [filter_queryRand_of_mem h₁ adj u r k o S y hmem,
        filter_queryRand_of_mem h₂ adj u r k o S y hmem]
      refine ih b S y fun ρ hagree => ?_
      have hub : ρ u r = b := hagree ⟨(u, r), hmem⟩
      have hle := hD ρ hagree
      rw [LCAQueryTree.randQueries_queryRand, hub] at hle
      omega
    · set S' : Finset (V × Fin T) := insert (u, r) S
      let extY (b : Fin (2 ^ B)) : S' → Fin (2 ^ B) := fun p =>
        if hp : p.1 = (u, r) then b
        else y ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left hp⟩
      rw [dens_queryRand_of_notMem h₁ adj u r k o S y hmem,
        dens_queryRand_of_notMem h₂ adj u r k o S y hmem]
      refine Finset.sum_congr rfl fun b _ => ih b S' (extY b) fun ρ hagree => ?_
      have hagreeS : ∀ p : S, ρ p.1.1 p.1.2 = y p := fun p => by
        have hne : p.1 ≠ (u, r) := fun heq => hmem (heq ▸ p.2)
        have := hagree ⟨p.1, Finset.mem_insert_of_mem p.2⟩
        simpa [extY, hne] using this
      have hub : ρ u r = b := by
        have := hagree ⟨(u, r), Finset.mem_insert_self _ _⟩
        simpa [extY] using this
      have hle := hD ρ hagreeS
      rw [LCAQueryTree.randQueries_queryRand, hub] at hle
      have hcardS' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hmem
      omega

/-- **LCA output-distribution invariance under `D`-wise independence**:
if a hash family `h : ι → (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)` is `D`-wise independent
and an adaptive `LCAQueryTree` `t` makes at most `D` random-tape queries on every input tape `ρ`,
then `t` has the exact same output probability under `hashTapePMF h` as under the full uniform
random tape `tapePMF V cfg`. -/
theorem prob_eval_eq_of_isKWiseIndependentHash {ι V O : Type*}
    [Fintype ι] [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} {D : ℕ}
    {h : ι → (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)}
    (hh : Cslib.Probability.IsKWiseIndependentHash D h)
    (adj : V → Fin cfg.maxDeg → Option V)
    (t : LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits O)
    (hD : ∀ ρ : RandTape V cfg, t.randQueries adj ρ ≤ D) (o : O) :
    prob (hashTapePMF hh.nonempty h) {ρ | t.eval adj ρ = o} =
      prob (tapePMF V cfg) {ρ | t.eval adj ρ = o} := by
  classical
  have : Nonempty ι := hh.nonempty
  have : Nonempty (Fin (2 ^ cfg.precBits)) := ⟨⟨0, Nat.pow_pos (by decide)⟩⟩
  have hid : Cslib.Probability.IsKWiseIndependentHash D
      (id : ((V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)) →
        (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)) :=
    Cslib.Probability.isKWiseIndependentHash_id D
  let y0 : (∅ : Finset (V × Fin cfg.rounds)) → Fin (2 ^ cfg.precBits) :=
    fun p => (Finset.notMem_empty _ p.2).elim
  have hdens := dens_eval_eq_of_isKWiseIndependentHash hh hid adj o t ∅ y0
    (fun ρ _ => by simpa using hD ρ)
  have hfilt₁ :
      ({i : ι | (∅ : Finset (V × Fin cfg.rounds)).restrict (h i) = y0 ∧
        t.eval adj (Function.curry (h i)) = o} : Finset ι) =
      ({i : ι | t.eval adj (hashTapeOf h i) = o} : Finset ι) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h' => h'.2, fun h' => ⟨funext fun p => (Finset.notMem_empty _ p.2).elim, h'⟩⟩
  have hfilt₂ :
      ({f : (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits) |
        (∅ : Finset (V × Fin cfg.rounds)).restrict (id f) = y0 ∧
        t.eval adj (Function.curry (id f)) = o} : Finset _) =
      ({f : (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits) |
        t.eval adj (Function.curry f) = o} : Finset _) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
    refine ⟨fun h' => h'.2, fun h' => ⟨funext fun p => (Finset.notMem_empty _ p.2).elim, h'⟩⟩
  rw [hfilt₁, hfilt₂] at hdens
  have hcurry :
      Finset.dens {f : (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits) |
        t.eval adj (Function.curry f) = o} =
      Finset.dens {ρ : RandTape V cfg | t.eval adj ρ = o} :=
    Fintype.dens_filter_comp_equiv (Equiv.curry V (Fin cfg.rounds) (Fin (2 ^ cfg.precBits)))
      (fun ρ => t.eval adj ρ = o)
  rw [hcurry] at hdens
  unfold hashTapePMF
  rw [tapePMF_eq, prob_map]
  change prob (Cslib.Probability.PMF.uniformOfFintype ι)
      {i : ι | t.eval adj (hashTapeOf h i) = o} =
    prob (Cslib.Probability.PMF.uniformOfFintype (RandTape V cfg)) {ρ | t.eval adj ρ = o}
  rw [prob_uniformOfFintype_eq_dens, prob_uniformOfFintype_eq_dens]
  exact_mod_cast hdens

end KWiseInvariance

/-! ### 3. Polynomial Hash over `GF(2^m)` and Bounded-Randomness Shattering -/

section PolynomialHash

/-- Field exponent `m = max(precBits, ⌈log₂(n * T + 1)⌉)` for the polynomial hash family over
`GaloisField 2 m`, ensuring both `n * T < 2^m` (domain injection) and `precBits ≤ m` (surjective
additive projection onto `precBits`-bit outputs). -/
def hashFieldExp (n : ℕ) (cfg : LocalConfig) : ℕ :=
  max cfg.precBits (Nat.clog 2 (n * cfg.rounds + 1))

theorem hashFieldExp_pos (n : ℕ) (cfg : LocalConfig) : 0 < hashFieldExp n cfg := by
  unfold hashFieldExp
  have h1 : 0 < cfg.precBits := by rw [cfg.precBits_eq, cfg.initShift_eq]; omega
  exact lt_of_lt_of_le h1 (le_max_left _ _)

theorem precBits_le_hashFieldExp (n : ℕ) (cfg : LocalConfig) :
    cfg.precBits ≤ hashFieldExp n cfg :=
  le_max_left cfg.precBits _

theorem domain_lt_two_pow_hashFieldExp (n : ℕ) (cfg : LocalConfig) :
    n * cfg.rounds < 2 ^ hashFieldExp n cfg := by
  have h1 : n * cfg.rounds + 1 ≤ 2 ^ Nat.clog 2 (n * cfg.rounds + 1) :=
    Nat.le_pow_clog (by decide) _
  have h2 : 2 ^ Nat.clog 2 (n * cfg.rounds + 1) ≤ 2 ^ hashFieldExp n cfg :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  omega

/-- Number of uniform random bits required for a `D`-wise independent polynomial hash family over
`GaloisField 2 (hashFieldExp n cfg)`. -/
def hashSeedBits (n : ℕ) (cfg : LocalConfig) (D : ℕ) : ℕ :=
  D * hashFieldExp n cfg

private noncomputable def boolEquivZMod2 : Bool ≃ ZMod 2 :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def gf2CoordEquiv (m : ℕ) (hm : m ≠ 0) :
    GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
  LinearEquiv.ofFinrankEq (GaloisField 2 m) (Fin m → ZMod 2)
    (by rw [GaloisField.finrank 2 hm, Module.finrank_pi, Fintype.card_fin])

private theorem card_gf2 (m : ℕ) (hm : m ≠ 0) [Fintype (GaloisField 2 m)] :
    Fintype.card (GaloisField 2 m) = 2 ^ m := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 m hm

private noncomputable def gf2SeedEquiv (D m : ℕ) (hm : m ≠ 0) :
    (Fin (D * m) → Bool) ≃ (Fin D → GaloisField 2 m) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin D) (Fin m) Bool)).trans
    (Equiv.arrowCongr (Equiv.refl (Fin D))
      ((Equiv.arrowCongr (Equiv.refl (Fin m)) boolEquivZMod2).trans
        (gf2CoordEquiv m hm).symm.toEquiv))

private noncomputable def gf2DomEmbed (V : Type*) [Fintype V] (cfg : LocalConfig) :
    V × Fin cfg.rounds ↪ GaloisField 2 (hashFieldExp (Fintype.card V) cfg) :=
  let m := hashFieldExp (Fintype.card V) cfg
  have hm : m ≠ 0 := (hashFieldExp_pos (Fintype.card V) cfg).ne'
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hle : Fintype.card (V × Fin cfg.rounds) ≤ 2 ^ m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_of_lt (domain_lt_two_pow_hashFieldExp (Fintype.card V) cfg)
  ((Fintype.equivFin (V × Fin cfg.rounds)).toEmbedding.trans
    (Fin.castLEEmb hle)).trans
    (Fintype.equivFinOfCardEq (card_gf2 m hm)).symm.toEmbedding

private noncomputable def gf2ProjHom (n : ℕ) (cfg : LocalConfig) :
    GaloisField 2 (hashFieldExp n cfg) →+ (Fin cfg.precBits → ZMod 2) :=
  let m := hashFieldExp n cfg
  have hm : m ≠ 0 := (hashFieldExp_pos n cfg).ne'
  let trunc : (Fin m → ZMod 2) →+ (Fin cfg.precBits → ZMod 2) :=
    { toFun := fun f i => f (Fin.castLE (precBits_le_hashFieldExp n cfg) i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  trunc.comp (gf2CoordEquiv m hm).toAddEquiv.toAddMonoidHom

private theorem gf2ProjHom_surjective (n : ℕ) (cfg : LocalConfig) :
    Function.Surjective (gf2ProjHom n cfg) := by
  let m := hashFieldExp n cfg
  have hm : m ≠ 0 := (hashFieldExp_pos n cfg).ne'
  intro g
  let f : Fin m → ZMod 2 := fun j =>
    if h : j.val < cfg.precBits then g ⟨j.val, h⟩ else 0
  refine ⟨(gf2CoordEquiv m hm).symm f, ?_⟩
  funext i
  change (gf2CoordEquiv m hm ((gf2CoordEquiv m hm).symm f))
    (Fin.castLE (precBits_le_hashFieldExp n cfg) i) = g i
  rw [LinearEquiv.apply_symm_apply]
  simp [f, i.isLt]

private noncomputable def zmod2PiEquivFin (B : ℕ) : (Fin B → ZMod 2) ≃ Fin (2 ^ B) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card])

/-- Raw `D`-wise independent polynomial hash mapping a `hashSeedBits n cfg D`-bit seed to an
uncurried random tape `(V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)`. -/
noncomputable def polyHashRaw (V : Type*) [Fintype V] (cfg : LocalConfig) (D : ℕ) :
    (Fin (hashSeedBits (Fintype.card V) cfg D) → Bool) →
      (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits) :=
  let m := hashFieldExp (Fintype.card V) cfg
  have hm : m ≠ 0 := (hashFieldExp_pos (Fintype.card V) cfg).ne'
  fun s x =>
    zmod2PiEquivFin cfg.precBits
      (gf2ProjHom (Fintype.card V) cfg
        (Cslib.Probability.polynomialHash (gf2SeedEquiv D m hm s) (gf2DomEmbed V cfg x)))

/-- Explicit `D`-wise independent polynomial hash mapping a uniform `hashSeedBits n cfg D`-bit
string to a `RandTape V cfg`. -/
noncomputable def polyHashTape (V : Type*) [Fintype V] (cfg : LocalConfig) (D : ℕ)
    (s : Fin (hashSeedBits (Fintype.card V) cfg D) → Bool) : RandTape V cfg :=
  hashTapeOf (polyHashRaw V cfg D) s

/-- **Theorem (`isKWiseIndependentHash_polyHashRaw`)**: `polyHashRaw V cfg D` is `D`-wise
independent over uniform `(hashSeedBits n cfg D)`-bit strings, constructed directly from
`Cslib.Probability.isKWiseIndependentHash_polynomialHash` over `GaloisField 2 m`. -/
theorem isKWiseIndependentHash_polyHashRaw (V : Type*) [Fintype V] (cfg : LocalConfig) (D : ℕ) :
    Cslib.Probability.IsKWiseIndependentHash D (polyHashRaw V cfg D) := by
  let m := hashFieldExp (Fintype.card V) cfg
  have hm : m ≠ 0 := (hashFieldExp_pos (Fintype.card V) cfg).ne'
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hpoly : Cslib.Probability.IsKWiseIndependentHash D
      (Cslib.Probability.polynomialHash (R := GaloisField 2 m) (k := D)) :=
    Cslib.Probability.isKWiseIndependentHash_polynomialHash D
  exact (((hpoly.comp_seedEquiv (gf2SeedEquiv D m hm)).comp
    (gf2DomEmbed V cfg).injective).comp_surjective_addMonoidHom
      (gf2ProjHom (Fintype.card V) cfg) (gf2ProjHom_surjective (Fintype.card V) cfg)).map_equiv
        (zmod2PiEquivFin cfg.precBits)

/-- Operational LCA checking whether every vertex in a finite set `U` is uncovered by the `T`-round
near-MIS algorithm (using at most `|U| * nearMISQueryBound cfg` random-tape queries). -/
noncomputable def checkAllUncoveredLCA {V : Type*} [DecidableEq V] (cfg : LocalConfig)
    (U : Finset V) : LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits Bool :=
  (LCAQueryTree.sequence (U.toList.map fun u => nearMISLCA cfg u)).bind fun sts =>
    LCAQueryTree.ret (sts.all fun st => st == LCAQueryTree.NearMISStatus.uncovered)

private theorem eval_checkAllUncoveredLCA {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (cfg : LocalConfig)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (U : Finset V) :
    (checkAllUncoveredLCA cfg U).eval O.lookup ρ = true ↔ U ⊆ uncoveredSet G cfg ρ := by
  unfold checkAllUncoveredLCA
  simp only [LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence, LCAQueryTree.eval_ret,
    List.all_eq_true, List.mem_map, beq_iff_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h u hu
    exact (eval_nearMISLCA_uncovered_iff cfg O ρ u).mp
      (h u (Finset.mem_toList.mpr hu))
  · intro hsub u hu
    exact (eval_nearMISLCA_uncovered_iff cfg O ρ u).mpr
      (hsub (Finset.mem_toList.mp hu))

private theorem randQueries_checkAllUncoveredLCA_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (O : AdjListOracle G cfg.maxDeg)
    (ρ : RandTape V cfg) (U : Finset V) :
    (checkAllUncoveredLCA cfg U).randQueries O.lookup ρ ≤ U.card * nearMISQueryBound cfg := by
  unfold checkAllUncoveredLCA
  rw [LCAQueryTree.randQueries_bind, LCAQueryTree.randQueries_sequence,
    LCAQueryTree.randQueries_ret, add_zero, List.map_map]
  calc (U.toList.map (fun u => (nearMISLCA cfg u).randQueries O.lookup ρ)).sum
      ≤ (U.toList.map fun _ => nearMISQueryBound cfg).sum := by
        refine List.sum_le_sum fun u _ => ?_
        have htot := (lemma_2_3_lca_simulation cfg hΔ O ρ u).2.2.2.1
        rw [LCAQueryTree.totalQueries_eq] at htot
        omega
    _ = U.toList.length * nearMISQueryBound cfg := by simp
    _ = U.card * nearMISQueryBound cfg := by rw [Finset.length_toList]

/-- **Bounded-randomness shattering transfer**: under ANY `D`-wise independent hash family `h`
with `D ≥ ((c + 1) * Nat.clog 2 n + 1) * nearMISQueryBound cfg`, all uncovered connected components
have size at most `(c + 1) * Nat.clog 2 n * (Δ + 1)⁴` with probability at least `1 - n⁻ᶜ`. -/
theorem shattering_of_isKWiseIndependentHash {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds)
    (c : ℕ) (hn2 : 2 ≤ Fintype.card V) {D : ℕ}
    (hD : ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * nearMISQueryBound cfg ≤ D)
    {h : ι → (V × Fin cfg.rounds) → Fin (2 ^ cfg.precBits)}
    (hh : Cslib.Probability.IsKWiseIndependentHash D h) :
    1 - ((Fintype.card V : ℝ) ^ c)⁻¹ ≤
      prob (hashTapePMF hh.nonempty h)
        {ρ | ∀ v : V, (inducedComp G (uncoveredSet G cfg ρ) v).card ≤
          ((c + 1) * Nat.clog 2 (Fintype.card V)) * (cfg.maxDeg + 1) ^ 4} := by
  let μ := hashTapePMF hh.nonempty h
  let O := AdjListOracle.ofSimpleGraph G hΔ
  set n := Fintype.card V
  let m := (c + 1) * Nat.clog 2 n
  have htail : ∀ v : V,
      prob μ {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} ≤
        ((2 : ℝ)⁻¹) ^ (m + 1) := by
    intro v
    have h1 := shattering_tail_of_disjoint_bound G hΔ μ v (k := m + 1) (by omega) fun U hU => ?_
    · simpa only [Nat.add_sub_cancel] using h1
    · obtain ⟨hcard, hdisj⟩ := mem_validTreeSets_spec G hU
      have hevent : {ρ : RandTape V cfg | U ⊆ uncoveredSet G cfg ρ} =
          {ρ | (checkAllUncoveredLCA cfg U).eval O.lookup ρ = true} := by
        ext ρ; exact (eval_checkAllUncoveredLCA cfg O ρ U).symm
      rw [hevent]
      have hq : ∀ ρ : RandTape V cfg, (checkAllUncoveredLCA cfg U).randQueries O.lookup ρ ≤ D :=
        fun ρ => (randQueries_checkAllUncoveredLCA_le cfg hΔ O ρ U).trans (by
          rw [hcard]; exact hD)
      rw [prob_eval_eq_of_isKWiseIndependentHash hh O.lookup (checkAllUncoveredLCA cfg U) hq true]
      rw [← hevent]
      have heq : {ρ : RandTape V cfg | U ⊆ uncoveredSet G cfg ρ} =
          {ρ | ∀ u ∈ U, u ∈ uncoveredSet G cfg ρ} := rfl
      rw [heq, ← hcard]
      exact lemma_2_13_local_analysis_disjoint G cfg hΔ hK hT U hdisj
  have hcomp :
      {ρ : RandTape V cfg | ∀ v : V,
        (inducedComp G (uncoveredSet G cfg ρ) v).card ≤ m * (cfg.maxDeg + 1) ^ 4} =
      ({ρ : RandTape V cfg | ∃ v : V,
        m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card})ᶜ := by
    ext ρ; simp
  rw [hcomp, prob_compl]
  have hcov :
      {ρ : RandTape V cfg | ∃ v : V,
        m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} ⊆
      ⋃ v ∈ (Finset.univ : Finset V),
        {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} := by
    intro ρ ⟨v, hv⟩; exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_univ v, hv⟩
  have hunion := (prob_mono μ hcov).trans (prob_biUnion_finset_le μ _ _)
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hpow_le : (n : ℝ) ^ (c + 1) ≤ (2 : ℝ) ^ m := by
    calc (n : ℝ) ^ (c + 1) ≤ ((2 : ℝ) ^ (Nat.clog 2 n)) ^ (c + 1) :=
          pow_le_pow_left₀ (by positivity) hn_le (c + 1)
      _ = (2 : ℝ) ^ m := by rw [← pow_mul]; congr 1; dsimp only [m]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsum :
      ∑ v ∈ (Finset.univ : Finset V),
        prob μ {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card} ≤
      ((n : ℝ) ^ c)⁻¹ := by
    calc ∑ v ∈ (Finset.univ : Finset V),
          prob μ {ρ | m * (cfg.maxDeg + 1) ^ 4 < (inducedComp G (uncoveredSet G cfg ρ) v).card}
        ≤ ∑ _v ∈ (Finset.univ : Finset V), ((2 : ℝ)⁻¹) ^ (m + 1) :=
          Finset.sum_le_sum fun v _ => htail v
      _ = (n : ℝ) * ((2 : ℝ)⁻¹) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((2 : ℝ)⁻¹) ^ m :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn_pos.le
      _ = (n : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by rw [inv_pow]
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (c + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hn_pos (c + 1)) hpow_le) hn_pos.le
      _ = ((n : ℝ) ^ c)⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (n : ℝ) ((n : ℝ) ^ c)⁻¹, mul_assoc,
            mul_inv_cancel₀ hn_pos.ne', mul_one]
  linarith

/-- Explicit `poly(Δ, log n)` upper bound on the field exponent `hashFieldExp n (stdLocalConfig Δ)`.
-/
theorem hashFieldExp_stdLocalConfig_le (n Δ : ℕ) :
    hashFieldExp n (stdLocalConfig Δ) ≤ (Nat.clog 2 n + 1) * (Δ + 2) ^ 65 := by
  have h1 : (stdLocalConfig Δ).precBits ≤ (Δ + 2) ^ 65 := by
    rw [(stdLocalConfig Δ).precBits_eq, (stdLocalConfig Δ).initShift_eq, stdLocalConfig_maxDeg,
      stdLocalConfig_rounds]
    have hc1 : Nat.clog 2 Δ ≤ Δ + 2 :=
      (Nat.clog_mono_right 2 (by omega : Δ ≤ Δ + 2)).trans (clog_add_two_le Δ)
    have hc2 : Nat.clog 2 (Δ + 2) ≤ Δ + 2 := clog_add_two_le Δ
    have hL : 1 ≤ localRoundsConst := by rw [localRoundsConst_eq]; norm_num
    have h3L : 3 * localRoundsConst ≤ (Δ + 2) ^ 61 := by
      have hconst : 3 * localRoundsConst ≤ 2 ^ 61 := by rw [localRoundsConst_eq]; norm_num
      exact hconst.trans (Nat.pow_le_pow_left (by omega) 61)
    have hlin : Nat.clog 2 Δ + 1 + localRoundsConst * (Nat.clog 2 (Δ + 2) + 1) ≤
        3 * localRoundsConst * (Δ + 2) + 2 * (Δ + 2) := by
      nlinarith
    have h65 : 3 * localRoundsConst * (Δ + 2) + 2 * (Δ + 2) ≤ (Δ + 2) ^ 65 := by
      have hterm1 : 3 * localRoundsConst * (Δ + 2) ≤ (Δ + 2) ^ 62 := by
        calc 3 * localRoundsConst * (Δ + 2) ≤ (Δ + 2) ^ 61 * (Δ + 2) :=
              Nat.mul_le_mul_right _ h3L
          _ = (Δ + 2) ^ 62 := by ring
      have hterm3 : 2 * (Δ + 2) ≤ (Δ + 2) ^ 62 := by
        calc 2 * (Δ + 2) ≤ (Δ + 2) * (Δ + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = (Δ + 2) ^ 2 := by ring
          _ ≤ (Δ + 2) ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 3 * localRoundsConst * (Δ + 2) + 2 * (Δ + 2)
          ≤ 2 * (Δ + 2) ^ 62 := by omega
        _ ≤ (Δ + 2) ^ 3 * (Δ + 2) ^ 62 :=
            Nat.mul_le_mul_right _ (by
              calc 2 ≤ 2 ^ 3 := by norm_num
                _ ≤ (Δ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3)
        _ = (Δ + 2) ^ 65 := by rw [← pow_add]
    exact hlin.trans h65
  have h2 : Nat.clog 2 (n * (stdLocalConfig Δ).rounds + 1) ≤
      (Nat.clog 2 n + 1) * (Δ + 2) ^ 65 := by
    have hT : (stdLocalConfig Δ).rounds ≤ (Δ + 2) ^ 64 := by
      rw [stdLocalConfig_rounds]
      have hc := clog_add_two_le Δ
      have h3L : 3 * localRoundsConst ≤ (Δ + 2) ^ 61 := by
        have hconst : 3 * localRoundsConst ≤ 2 ^ 61 := by rw [localRoundsConst_eq]; norm_num
        exact hconst.trans (Nat.pow_le_pow_left (by omega) 61)
      calc localRoundsConst * (Nat.clog 2 (Δ + 2) + 1)
          ≤ 3 * localRoundsConst * (Δ + 2) := by nlinarith
        _ ≤ (Δ + 2) ^ 61 * (Δ + 2) := Nat.mul_le_mul_right _ h3L
        _ = (Δ + 2) ^ 62 := by ring
        _ ≤ (Δ + 2) ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : n * (stdLocalConfig Δ).rounds + 1 ≤
        2 ^ (Nat.clog 2 n + 64 * (Nat.clog 2 (Δ + 2) + 1) + 1) := by
      have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      have hD : Δ + 2 ≤ 2 ^ (Nat.clog 2 (Δ + 2) + 1) :=
        (Nat.le_pow_clog (by decide) (Δ + 2)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hTpow : (stdLocalConfig Δ).rounds ≤ 2 ^ (64 * (Nat.clog 2 (Δ + 2) + 1)) := by
        calc (stdLocalConfig Δ).rounds ≤ (Δ + 2) ^ 64 := hT
          _ ≤ (2 ^ (Nat.clog 2 (Δ + 2) + 1)) ^ 64 := Nat.pow_le_pow_left hD 64
          _ = 2 ^ (64 * (Nat.clog 2 (Δ + 2) + 1)) := by rw [← pow_mul]; congr 1; ring
      have hmul : n * (stdLocalConfig Δ).rounds ≤
          2 ^ (Nat.clog 2 n + 64 * (Nat.clog 2 (Δ + 2) + 1)) := by
        rw [pow_add]
        exact Nat.mul_le_mul hn hTpow
      have hpos : 1 ≤ 2 ^ (Nat.clog 2 n + 64 * (Nat.clog 2 (Δ + 2) + 1)) :=
        Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
    have hclog : Nat.clog 2 (n * (stdLocalConfig Δ).rounds + 1) ≤
        Nat.clog 2 n + 64 * (Nat.clog 2 (Δ + 2) + 1) + 1 :=
      (Nat.clog_mono_right 2 hpow).trans_eq (Nat.clog_pow 2 _ (by decide))
    have h64 : 64 * (Nat.clog 2 (Δ + 2) + 1) + 1 ≤ (Δ + 2) ^ 65 := by
      have hc := clog_add_two_le Δ
      have hlin : 64 * (Nat.clog 2 (Δ + 2) + 1) + 1 ≤ 129 * (Δ + 2) := by omega
      have h129 : 129 ≤ (Δ + 2) ^ 8 := by
        calc 129 ≤ 2 ^ 8 := by norm_num
          _ ≤ (Δ + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      calc 64 * (Nat.clog 2 (Δ + 2) + 1) + 1
          ≤ 129 * (Δ + 2) := hlin
        _ ≤ (Δ + 2) ^ 8 * (Δ + 2) := Nat.mul_le_mul_right _ h129
        _ = (Δ + 2) ^ 9 := by ring
        _ ≤ (Δ + 2) ^ 65 := Nat.pow_le_pow_right (by omega) (by omega)
    have hge1 : 1 ≤ (Δ + 2) ^ 65 := Nat.one_le_pow _ _ (by omega)
    calc Nat.clog 2 (n * (stdLocalConfig Δ).rounds + 1)
        ≤ Nat.clog 2 n * 1 + (Δ + 2) ^ 65 := by omega
      _ ≤ Nat.clog 2 n * (Δ + 2) ^ 65 + (Δ + 2) ^ 65 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hge1) _
      _ = (Nat.clog 2 n + 1) * (Δ + 2) ^ 65 := by ring
  unfold hashFieldExp
  exact max_le (h1.trans (Nat.le_mul_of_pos_left _ (by omega))) h2

/-- Universal constant exponent for **Theorem 1.1** (`poly(Δ)` query complexity and
`poly(Δ, log n)` random-bit length). -/
def mainPolyExp : ℕ :=
  polyDegExp + 65

end PolynomialHash

/-! ### 4. Main Theorem (Theorem 1.1) and Unconditional Non-Degenerate Witness -/

section MainTheorem

private theorem theorem_1_1_expect {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u, G.degree u ≤ Δ) (O : AdjListOracle G Δ) :
    ∀ v : V,
      expect (tapePMF V (stdLocalConfig Δ))
        (fun ρ => ((completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalQueries
          O.lookup ρ : ℝ)) ≤ ((Δ + 2 : ℕ) : ℝ) ^ mainPolyExp ∧
      expect (tapePMF V (stdLocalConfig Δ))
        (fun ρ => ((completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalSteps
          O.lookup ρ : ℝ)) ≤ ((Δ + 2 : ℕ) : ℝ) ^ mainPolyExp := by
  have h216 := theorem_2_16_complete_lca G (stdLocalConfig Δ) hΔ le_rfl le_rfl O
  intro v
  constructor
  · have hq := query_with_shattering_stdLocalConfig_le Δ 1
    simp only [one_mul] at hq
    have hbound : (((Δ + 1) ^ 4 + 1) * completeMISQueryFactor (stdLocalConfig Δ) : ℕ) ≤
        (Δ + 2) ^ mainPolyExp := by
      calc ((Δ + 1) ^ 4 + 1) * completeMISQueryFactor (stdLocalConfig Δ)
          ≤ 2 * (Δ + 2) ^ (polyDegExp + 7) := hq
        _ ≤ (Δ + 2) * (Δ + 2) ^ (polyDegExp + 7) := Nat.mul_le_mul_right _ (by omega)
        _ = (Δ + 2) ^ (polyDegExp + 8) := by ring
        _ ≤ (Δ + 2) ^ mainPolyExp :=
            Nat.pow_le_pow_right (by omega) (by unfold mainPolyExp; omega)
    have hboundR :
        (((Δ + 1 : ℕ) : ℝ) ^ 4 + 1) * (completeMISQueryFactor (stdLocalConfig Δ) : ℝ) ≤
          ((Δ + 2 : ℕ) : ℝ) ^ mainPolyExp := by
      exact_mod_cast hbound
    exact (h216.2.2.2.2 v).1.trans hboundR
  · have hF := completeMISStepFactor_stdLocalConfig_le Δ
    have hbound : 6 * (Δ + 1) ^ 8 * completeMISStepFactor (stdLocalConfig Δ) ≤
        (Δ + 2) ^ mainPolyExp := by
      have h6 : 6 ≤ (Δ + 2) ^ 3 :=
        (show 6 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_left (by omega) 3)
      have h8 : (Δ + 1) ^ 8 ≤ (Δ + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      calc 6 * (Δ + 1) ^ 8 * completeMISStepFactor (stdLocalConfig Δ)
          ≤ (Δ + 2) ^ 3 * (Δ + 2) ^ 8 * (Δ + 2) ^ (polyDegExp + 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul h6 h8) hF
        _ = (Δ + 2) ^ (polyDegExp + 15) := by ring
        _ ≤ (Δ + 2) ^ mainPolyExp :=
            Nat.pow_le_pow_right (by omega) (by unfold mainPolyExp; omega)
    have hboundR :
        6 * ((Δ + 1 : ℕ) : ℝ) ^ 8 * (completeMISStepFactor (stdLocalConfig Δ) : ℝ) ≤
          ((Δ + 2 : ℕ) : ℝ) ^ mainPolyExp := by
      exact_mod_cast hbound
    exact (h216.2.2.2.2 v).2.trans hboundR

private theorem pow_mainPolyExp_ge (Δ : ℕ) :
    (Δ + 2) ^ (polyDegExp + 7) ≤ (Δ + 2) ^ mainPolyExp ∧
    (Δ + 2) ^ (polyDegExp + 14) ≤ (Δ + 2) ^ mainPolyExp :=
  ⟨Nat.pow_le_pow_right (by omega) (by unfold mainPolyExp; omega),
   Nat.pow_le_pow_right (by omega) (by unfold mainPolyExp; omega)⟩

private theorem theorem_1_1_eps {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u, G.degree u ≤ Δ) (O : AdjListOracle G Δ) :
    ∀ (v : V) {ε : ℝ}, 0 < ε →
      1 - ε ≤ prob (tapePMF V (stdLocalConfig Δ))
        {ρ | (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalQueries O.lookup ρ ≤
            (Nat.clog 2 (Nat.ceil ε⁻¹) + 1) * (Δ + 2) ^ mainPolyExp ∧
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalSteps O.lookup ρ ≤
            (Nat.clog 2 (Nat.ceil ε⁻¹) + 1) ^ 2 * (Δ + 2) ^ mainPolyExp} := by
  have ⟨hpowE, hpowES⟩ := pow_mainPolyExp_ge Δ
  intro v ε hε
  refine ((theorem_2_16_complete_lca G (stdLocalConfig Δ) hΔ le_rfl le_rfl O).2.2.2.1
      v hε).trans (prob_mono (tapePMF V (stdLocalConfig Δ)) fun ρ hρ => ?_)
  exact ⟨hρ.1.trans ((query_with_shattering_stdLocalConfig_le Δ (Nat.clog 2 (Nat.ceil ε⁻¹))).trans
      (Nat.mul_le_mul_left _ hpowE)),
    hρ.2.trans ((steps_with_shattering_stdLocalConfig_le Δ (Nat.clog 2 (Nat.ceil ε⁻¹))).trans
      (Nat.mul_le_mul_left _ hpowES))⟩

private theorem theorem_1_1_whp {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u, G.degree u ≤ Δ) (O : AdjListOracle G Δ) :
    ∀ (c : ℕ), 2 ≤ Fintype.card V →
      1 - ((Fintype.card V : ℝ) ^ c)⁻¹ ≤ prob (tapePMF V (stdLocalConfig Δ))
        {ρ | ∀ v : V,
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalQueries O.lookup ρ ≤
            ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * (Δ + 2) ^ mainPolyExp ∧
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalSteps O.lookup ρ ≤
            ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) ^ 2 * (Δ + 2) ^ mainPolyExp} := by
  have ⟨hpowE, hpowES⟩ := pow_mainPolyExp_ge Δ
  intro c hn2
  refine ((theorem_2_16_complete_lca G (stdLocalConfig Δ) hΔ le_rfl le_rfl O).2.2.1
      c hn2).trans (prob_mono (tapePMF V (stdLocalConfig Δ)) fun ρ hρ v => ?_)
  exact ⟨(hρ v).1.trans
      ((query_with_shattering_stdLocalConfig_le Δ ((c + 1) * Nat.clog 2 (Fintype.card V))).trans
        (Nat.mul_le_mul_left _ hpowE)),
    (hρ v).2.trans
      ((steps_with_shattering_stdLocalConfig_le Δ ((c + 1) * Nat.clog 2 (Fintype.card V))).trans
        (Nat.mul_le_mul_left _ hpowES))⟩

private theorem theorem_1_1_bounded {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u, G.degree u ≤ Δ) (O : AdjListOracle G Δ) :
    ∀ (c : ℕ), 2 ≤ Fintype.card V →
      let cfg := stdLocalConfig Δ
      let n := Fintype.card V
      let D := ((c + 1) * Nat.clog 2 n + 1) * nearMISQueryBound cfg
      let seedBits := hashSeedBits n cfg D
      seedBits ≤ ((c + 1) * Nat.clog 2 n + 1) * (Nat.clog 2 n + 1) * (Δ + 2) ^ mainPolyExp ∧
      (∀ s : Fin seedBits → Bool,
        Maximal G.IsIndepSet (completeMIS G cfg (polyHashTape V cfg D s) : Set V)) ∧
      (∀ (s : Fin seedBits → Bool) (v : V),
        (completeMISLCA cfg n v).eval O.lookup (polyHashTape V cfg D s) =
          decide (v ∈ completeMIS G cfg (polyHashTape V cfg D s))) ∧
      1 - ((n : ℝ) ^ c)⁻¹ ≤
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin seedBits → Bool))
          {s | ∀ v : V,
            (completeMISLCA cfg n v).totalQueries O.lookup (polyHashTape V cfg D s) ≤
              ((c + 1) * Nat.clog 2 n + 1) * (Δ + 2) ^ mainPolyExp ∧
            (completeMISLCA cfg n v).totalSteps O.lookup (polyHashTape V cfg D s) ≤
              ((c + 1) * Nat.clog 2 n + 1) ^ 2 * (Δ + 2) ^ mainPolyExp} := by
  intro c hn2
  dsimp only
  have h216 := theorem_2_16_complete_lca G (stdLocalConfig Δ) hΔ le_rfl le_rfl O
  have ⟨hpowE, hpowES⟩ := pow_mainPolyExp_ge Δ
  have hbits :
      hashSeedBits (Fintype.card V) (stdLocalConfig Δ)
          (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
            nearMISQueryBound (stdLocalConfig Δ)) ≤
        ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * (Nat.clog 2 (Fintype.card V) + 1) *
          (Δ + 2) ^ mainPolyExp := by
    rw [hashSeedBits]
    have hq := nearMISQueryBound_stdLocalConfig_le Δ
    have hm := hashFieldExp_stdLocalConfig_le (Fintype.card V) Δ
    calc (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * nearMISQueryBound (stdLocalConfig Δ)) *
          hashFieldExp (Fintype.card V) (stdLocalConfig Δ)
        ≤ (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * (Δ + 2) ^ polyDegExp) *
            ((Nat.clog 2 (Fintype.card V) + 1) * (Δ + 2) ^ 65) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) hm
      _ = ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * (Nat.clog 2 (Fintype.card V) + 1) *
            (Δ + 2) ^ mainPolyExp := by
          unfold mainPolyExp
          rw [pow_add]
          ring
  refine ⟨hbits, fun s => h216.1 _, fun s v => h216.2.1 _ v, ?_⟩
  have hh := isKWiseIndependentHash_polyHashRaw V (stdLocalConfig Δ)
    (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * nearMISQueryBound (stdLocalConfig Δ))
  have hshat := shattering_of_isKWiseIndependentHash G (stdLocalConfig Δ) hΔ le_rfl le_rfl c
    hn2 le_rfl hh
  have hmono :
      prob (hashTapePMF hh.nonempty (polyHashRaw V (stdLocalConfig Δ)
          (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * nearMISQueryBound (stdLocalConfig Δ))))
        {ρ | ∀ v : V, (inducedComp G (uncoveredSet G (stdLocalConfig Δ) ρ) v).card ≤
          ((c + 1) * Nat.clog 2 (Fintype.card V)) * (Δ + 1) ^ 4} ≤
      prob (Cslib.Probability.PMF.uniformOfFintype (Fin (hashSeedBits (Fintype.card V)
          (stdLocalConfig Δ) (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
            nearMISQueryBound (stdLocalConfig Δ))) → Bool))
        {s | ∀ v : V,
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalQueries O.lookup
              (polyHashTape V (stdLocalConfig Δ) (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
                nearMISQueryBound (stdLocalConfig Δ)) s) ≤
            ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * (Δ + 2) ^ mainPolyExp ∧
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalSteps O.lookup
              (polyHashTape V (stdLocalConfig Δ) (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
                nearMISQueryBound (stdLocalConfig Δ)) s) ≤
            ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) ^ 2 * (Δ + 2) ^ mainPolyExp} := by
    unfold hashTapePMF
    rw [prob_map]
    refine prob_mono _ fun s hs v => ?_
    have hq := totalQueries_completeMISLCA_le (stdLocalConfig Δ) hΔ O
      (polyHashTape V (stdLocalConfig Δ) (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
        nearMISQueryBound (stdLocalConfig Δ)) s) v (Finset.card_le_univ _)
    have hs' := totalSteps_completeMISLCA_le (stdLocalConfig Δ) hΔ O
      (polyHashTape V (stdLocalConfig Δ) (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
        nearMISQueryBound (stdLocalConfig Δ)) s) v (Finset.card_le_univ _)
    have hstepQ :
        ((inducedComp G (uncoveredSet G (stdLocalConfig Δ) (polyHashTape V (stdLocalConfig Δ)
            (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
              nearMISQueryBound (stdLocalConfig Δ)) s)) v).card + 1) *
          completeMISQueryFactor (stdLocalConfig Δ) ≤
        (((c + 1) * Nat.clog 2 (Fintype.card V)) * (Δ + 1) ^ 4 + 1) *
          completeMISQueryFactor (stdLocalConfig Δ) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (hs v) 1)
    have hstepS :
        ((inducedComp G (uncoveredSet G (stdLocalConfig Δ) (polyHashTape V (stdLocalConfig Δ)
            (((c + 1) * Nat.clog 2 (Fintype.card V) + 1) *
              nearMISQueryBound (stdLocalConfig Δ)) s)) v).card + 1) ^ 2 *
          completeMISStepFactor (stdLocalConfig Δ) ≤
        (((c + 1) * Nat.clog 2 (Fintype.card V)) * (Δ + 1) ^ 4 + 1) ^ 2 *
          completeMISStepFactor (stdLocalConfig Δ) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hs v) 1) 2)
    exact ⟨(hq.trans hstepQ).trans
        ((query_with_shattering_stdLocalConfig_le Δ ((c + 1) * Nat.clog 2 (Fintype.card V))).trans
          (Nat.mul_le_mul_left _ hpowE)),
      (hs'.trans hstepS).trans
        ((steps_with_shattering_stdLocalConfig_le Δ ((c + 1) * Nat.clog 2 (Fintype.card V))).trans
          (Nat.mul_le_mul_left _ hpowES))⟩
  exact hshat.trans hmono

/-- **Theorem 1.1 (`main.tex:205-206`, Local Computation of Maximal Independent Set)**:
For the explicit universal constant exponent `E = mainPolyExp` (independent of `V`, `G`, `Δ`, `n`,
`c`, `ε`) and canonical configuration `cfg = stdLocalConfig Δ`:

1. **Full-randomness MIS LCA**: `completeMISLCA cfg n v` computes the globally consistent maximal
   independent set `completeMIS G cfg ρ` (`Maximal G.IsIndepSet`) with exact operational agreement
   for every adjacency-list oracle `O` and random tape `ρ`, using:
   - **Expected `poly(Δ)` queries & steps**: `𝔼[totalQueries] ≤ (Δ + 2) ^ E` and
     `𝔼[totalSteps] ≤ (Δ + 2) ^ E`.
   - **Per-vertex `ε`-bound**: for every `v` and `ε > 0`, with probability at least `1 - ε`,
     `totalQueries ≤ (Nat.clog 2 ⌈ε⁻¹⌉ + 1) * (Δ + 2) ^ E` and
     `totalSteps ≤ (Nat.clog 2 ⌈ε⁻¹⌉ + 1) ^ 2 * (Δ + 2) ^ E`.
   - **All-vertices w.h.p. bound**: for every `c : ℕ` and `2 ≤ n`, with probability at least
     `1 - n⁻ᶜ`, EVERY vertex `v` uses at most `((c + 1) * Nat.clog 2 n + 1) * (Δ + 2) ^ E`
     queries and `((c + 1) * Nat.clog 2 n + 1) ^ 2 * (Δ + 2) ^ E` computation steps.
2. **Bounded-randomness MIS LCA (`poly(Δ, log n)` random bits, queries & steps)**:
   for every `c : ℕ` and `2 ≤ n`, setting `D = ((c + 1) * Nat.clog 2 n + 1) * nearMISQueryBound cfg`
   and `seedBits = hashSeedBits n cfg D`, the explicit polynomial hash
   `polyHashTape V cfg D : (Fin seedBits → Bool) → RandTape V cfg` satisfies:
   - **`poly(Δ, log n)` random bits**:
     `seedBits ≤ ((c + 1) * Nat.clog 2 n + 1) * (Nat.clog 2 n + 1) * (Δ + 2) ^ E`.
   - **Deterministic MIS & exact LCA agreement** for every `seedBits`-bit seed `s`.
   - **All-vertices w.h.p. `poly(Δ) log n` queries & `poly(Δ) log² n` steps** under a uniform
     `seedBits`-bit string with probability at least `1 - n⁻ᶜ`. -/
theorem theorem_1_1_main {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u, G.degree u ≤ Δ) (O : AdjListOracle G Δ) :
    -- Part 1: Full-randomness MIS LCA
    (∀ ρ : RandTape V (stdLocalConfig Δ),
      Maximal G.IsIndepSet (completeMIS G (stdLocalConfig Δ) ρ : Set V)) ∧
    (∀ (ρ : RandTape V (stdLocalConfig Δ)) (v : V),
      (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).eval O.lookup ρ =
        decide (v ∈ completeMIS G (stdLocalConfig Δ) ρ)) ∧
    (∀ v : V,
      expect (tapePMF V (stdLocalConfig Δ))
        (fun ρ => ((completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalQueries
          O.lookup ρ : ℝ)) ≤ ((Δ + 2 : ℕ) : ℝ) ^ mainPolyExp ∧
      expect (tapePMF V (stdLocalConfig Δ))
        (fun ρ => ((completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalSteps
          O.lookup ρ : ℝ)) ≤ ((Δ + 2 : ℕ) : ℝ) ^ mainPolyExp) ∧
    (∀ (v : V) {ε : ℝ}, 0 < ε →
      1 - ε ≤ prob (tapePMF V (stdLocalConfig Δ))
        {ρ | (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalQueries O.lookup ρ ≤
            (Nat.clog 2 (Nat.ceil ε⁻¹) + 1) * (Δ + 2) ^ mainPolyExp ∧
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalSteps O.lookup ρ ≤
            (Nat.clog 2 (Nat.ceil ε⁻¹) + 1) ^ 2 * (Δ + 2) ^ mainPolyExp}) ∧
    (∀ (c : ℕ), 2 ≤ Fintype.card V →
      1 - ((Fintype.card V : ℝ) ^ c)⁻¹ ≤ prob (tapePMF V (stdLocalConfig Δ))
        {ρ | ∀ v : V,
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalQueries O.lookup ρ ≤
            ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) * (Δ + 2) ^ mainPolyExp ∧
          (completeMISLCA (stdLocalConfig Δ) (Fintype.card V) v).totalSteps O.lookup ρ ≤
            ((c + 1) * Nat.clog 2 (Fintype.card V) + 1) ^ 2 * (Δ + 2) ^ mainPolyExp}) ∧
    -- Part 2: Bounded-randomness MIS LCA using `poly(Δ, log n)` random bits
    (∀ (c : ℕ), 2 ≤ Fintype.card V →
      let cfg := stdLocalConfig Δ
      let n := Fintype.card V
      let D := ((c + 1) * Nat.clog 2 n + 1) * nearMISQueryBound cfg
      let seedBits := hashSeedBits n cfg D
      seedBits ≤ ((c + 1) * Nat.clog 2 n + 1) * (Nat.clog 2 n + 1) * (Δ + 2) ^ mainPolyExp ∧
      (∀ s : Fin seedBits → Bool,
        Maximal G.IsIndepSet (completeMIS G cfg (polyHashTape V cfg D s) : Set V)) ∧
      (∀ (s : Fin seedBits → Bool) (v : V),
        (completeMISLCA cfg n v).eval O.lookup (polyHashTape V cfg D s) =
          decide (v ∈ completeMIS G cfg (polyHashTape V cfg D s))) ∧
      1 - ((n : ℝ) ^ c)⁻¹ ≤
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin seedBits → Bool))
          {s | ∀ v : V,
            (completeMISLCA cfg n v).totalQueries O.lookup (polyHashTape V cfg D s) ≤
              ((c + 1) * Nat.clog 2 n + 1) * (Δ + 2) ^ mainPolyExp ∧
            (completeMISLCA cfg n v).totalSteps O.lookup (polyHashTape V cfg D s) ≤
              ((c + 1) * Nat.clog 2 n + 1) ^ 2 * (Δ + 2) ^ mainPolyExp}) :=
  ⟨(theorem_2_16_complete_lca G (stdLocalConfig Δ) hΔ le_rfl le_rfl O).1,
    (theorem_2_16_complete_lca G (stdLocalConfig Δ) hΔ le_rfl le_rfl O).2.1,
    theorem_1_1_expect G hΔ O, theorem_1_1_eps G hΔ O,
    theorem_1_1_whp G hΔ O, theorem_1_1_bounded G hΔ O⟩

/-- Concrete non-degenerate 4-cycle graph `C₄` on `Fin 4` used to witness joint non-vacuity of
`theorem_1_1_main` (`4` vertices, `4` edges, maximum degree `Δ = 2`, `2 ≤ n`). -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance instDecidableRelCycle4Adj : DecidableRel cycle4Graph.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

/-- **Unconditional non-degenerate joint non-vacuity witness** for `theorem_1_1_main` on `C₄`:
simultaneously realizes a nontrivial connected 2-regular graph (`Δ = 2`, `n = 4 ≥ 2`), an explicit
`AdjListOracle cycle4Graph 2`, and all conclusions of `theorem_1_1_main` (including the bounded-
randomness polynomial-hash MIS LCA at `c = 2` for both queries and steps) with zero extra
hypotheses. -/
theorem theorem_1_1_nonvacuous_cycle4 :
    let cfg := stdLocalConfig 2
    let n := Fintype.card (Fin 4)
    let O : AdjListOracle cycle4Graph 2 :=
      AdjListOracle.ofSimpleGraph cycle4Graph (fun u => by fin_cases u <;> decide)
    let D := ((2 + 1) * Nat.clog 2 n + 1) * nearMISQueryBound cfg
    let seedBits := hashSeedBits n cfg D
    n = 4 ∧
    (∀ u : Fin 4, cycle4Graph.degree u = 2) ∧
    (∀ ρ : RandTape (Fin 4) cfg,
      Maximal cycle4Graph.IsIndepSet (completeMIS cycle4Graph cfg ρ : Set (Fin 4))) ∧
    (∀ (ρ : RandTape (Fin 4) cfg) (v : Fin 4),
      (completeMISLCA cfg n v).eval O.lookup ρ = decide (v ∈ completeMIS cycle4Graph cfg ρ)) ∧
    (∀ v : Fin 4,
      expect (tapePMF (Fin 4) cfg)
        (fun ρ => ((completeMISLCA cfg n v).totalQueries O.lookup ρ : ℝ)) ≤
        ((2 + 2 : ℕ) : ℝ) ^ mainPolyExp ∧
      expect (tapePMF (Fin 4) cfg)
        (fun ρ => ((completeMISLCA cfg n v).totalSteps O.lookup ρ : ℝ)) ≤
        ((2 + 2 : ℕ) : ℝ) ^ mainPolyExp) ∧
    (1 - ((n : ℝ) ^ 2)⁻¹ ≤
      prob (Cslib.Probability.PMF.uniformOfFintype (Fin seedBits → Bool))
        {s | ∀ v : Fin 4,
          (completeMISLCA cfg n v).totalQueries O.lookup (polyHashTape (Fin 4) cfg D s) ≤
            ((2 + 1) * Nat.clog 2 n + 1) * (2 + 2) ^ mainPolyExp ∧
          (completeMISLCA cfg n v).totalSteps O.lookup (polyHashTape (Fin 4) cfg D s) ≤
            ((2 + 1) * Nat.clog 2 n + 1) ^ 2 * (2 + 2) ^ mainPolyExp}) := by
  have hdeg : ∀ u : Fin 4, cycle4Graph.degree u = 2 := fun u => by fin_cases u <;> decide
  have hΔ : ∀ u : Fin 4, cycle4Graph.degree u ≤ 2 := fun u => (hdeg u).le
  let O := AdjListOracle.ofSimpleGraph cycle4Graph hΔ
  have hmain := theorem_1_1_main cycle4Graph hΔ O
  exact ⟨Fintype.card_fin 4, hdeg, hmain.1, hmain.2.1, hmain.2.2.1,
    (hmain.2.2.2.2.2 2 (by decide)).2.2.2⟩

attribute [nolint defsWithUnderscore]
  stdLocalConfig polyDegExp hashTapeOf hashTapePMF hashFieldExp hashSeedBits polyHashRaw
  polyHashTape checkAllUncoveredLCA mainPolyExp cycle4Graph instDecidableRelCycle4Adj

end MainTheorem

end Papers.arxiv_2210_01104
