/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. S. Bhargav, Sagnik Dutta, Nitin Saxena,
   "Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits",
   lipics-mfcs-2022-18, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.18. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Order.Basic
public import Papers.lipics_mfcs_2022_18.DiophantineSeq

import CslibFrontier.Computability.Circuit.Arithmetic.CircuitLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 1 & 4: Set-Multilinear and General Constant-Depth Circuit Lower Bounds

This file proves Lemma 7, Theorem 2 (set-multilinear formula and circuit lower bounds), and
Theorem 1 (general constant-depth circuit lower bounds, golden-ratio asymptotics, and the
`d = o(log N)` / `Δ ≤ (1/4) log_φ(log d)` remark regime) of Bhargav–Dutta–Saxena (MFCS 2022),
all under standard Lean axioms.

## Main results

- `Papers.«lipics-mfcs-2022-18».lemma7_relRank_le_one`, `lemma7_relRank_le_two`,
  `lemma7_relRank_le`: Lemma 7 relative-rank upper bounds for product-depths `Δ = 1`, `Δ = 2`,
  and general `Δ ≥ 3`.
- `Papers.«lipics-mfcs-2022-18».theorem2_setMultilinear_formula_lower_bound`,
  `theorem2_setMultilinear_circuit_lower_bound`, `theorem2_nonvacuity`: Theorem 2
  set-multilinear formula/circuit lower bounds for `IMM_{n, d}` and unconditional non-vacuity.
- `Papers.«lipics-mfcs-2022-18».fibOffset_le_goldenRatio_pow`,
  `half_goldenRatio_pow_le_fibOffset`, `fibOffset_lt_two_pow`: golden-ratio asymptotics for `F(n)`.
- `Papers.«lipics-mfcs-2022-18».theorem1_general_circuit_lower_bound_explicit`,
  `theorem1_general_circuit_lower_bound`, `theorem1_asymptotic_of_little_o`,
  `theorem1_remark_regime`, `theorem1_nonvacuity`: Theorem 1 general constant-depth circuit
  lower bounds over any field, asymptotic `d = o(log N / log log N)` derivation, remark regime,
  and unconditional non-vacuity.
-/

public section

namespace Papers.lipics_mfcs_2022_18

open MvPolynomial Cslib.Circuits.Arithmetic Filter
open scoped Topology

/-! ### Part 1: Lemma 7 — Relative-Rank Upper Bound -/

section Lemma7

private theorem muExp_eq (Δ : ℕ) : muExp Δ = 1 / (fibGap Δ : ℝ) := rfl

private theorem lbWord_eq (p q k d : ℕ) :
    lbWord p q k d = greedyWord ((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)) k d := rfl

private theorem natAbs_sum_cast_eq {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d)) :
    ((∑ i ∈ T, w i).natAbs : ℝ) = |∑ i ∈ T, (w i : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sum]

/-- Relative-rank upper bound for product-depth `≤ 1` on any word whose entries have magnitude
at least `k / 2`. -/
private theorem relRank_le_depth_one {K : Type*} [Field K] {N d k : ℕ}
    {blk : Fin N → Fin d} {w : Fin d → ℤ}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ (w i).natAbs)
    (hw : ∀ i, (k : ℝ) / 2 ≤ ((w i).natAbs : ℝ))
    {S : Finset (Fin d)} {F : SPFormula K N}
    (hF : F.IsSetMultilinear blk S) (hF1 : F.productDepth ≤ 1) :
    relRank blk (wordPos w ∩ S) (wordNeg w ∩ S) F.polynomial ≤
      (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) / 4)) := by
  have hsmall (U : Finset (Fin d)) (hU : U.card ≤ 1) (f : MvPolynomial (Fin N) K) :
      relRank blk (wordPos w ∩ U) (wordNeg w ∩ U) f ≤
        (2 : ℝ) ^ (-((U.card : ℝ) * ((k : ℝ) / 4))) := by
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simpa using relRank_le_one blk _ _ f
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hU hne.card_pos)
      refine (relRank_le_two_rpow_abs_sum w hblk {i} f).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      have hi := hw i
      rw [Nat.cast_natAbs, Int.cast_abs] at hi
      linarith
  have hnode (G : SPFormula K N) : (1 : ℝ) ≤ (G.nodeCount : ℝ) := by
    exact_mod_cast Cslib.Circuits.Formula.nodeCount_pos G
  refine SPFormula.relRank_polynomial_le_nodeCount_mul (wordPos w) (wordNeg w) 1
    (fun U => (2 : ℝ) ^ (-((k : ℝ) * (U.card : ℝ) / 4))) (fun _ => by positivity)
    (fun U hU f => (hsmall U hU f).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring)))
    ?_ hF hF1
  intro m G T hT hG hGΔ
  rw [SPFormula.polynomial_mul]
  refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ (hT.set_pairwise _)
    (fun j _ => (hG j).isSetMultilinear_polynomial) ((k : ℝ) / 4) fun j _ => ?_).trans ?_
  · rcases (hG j).card_le_one_or_polynomial_eq_zero (Nat.lt_one_iff.mp (hGΔ j)) with h | h
    · exact hsmall _ h _
    · rw [h, relRank_zero]; positivity
  · exact (congrArg ((2 : ℝ) ^ ·) (by ring)).trans_le
      (le_mul_of_one_le_left (by positivity) (hnode _))

/-- **Lemma 7 (`Δ = 1`)**: For any word `w` with `|w i| ≥ k / 2` and any set-multilinear formula
of product-depth `≤ 1` on `S` with `|S| ≥ λ / 8`, `relrk_{w|S}(F) ≤ nodeCount(F) · 2^{-k λ / 256}`.
-/
theorem lemma7_relRank_le_one {K : Type*} [Field K] {N d k lam : ℕ}
    {blk : Fin N → Fin d} {w : Fin d → ℤ}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ (w i).natAbs)
    (hw : ∀ i, (k : ℝ) / 2 ≤ ((w i).natAbs : ℝ))
    {S : Finset (Fin d)} (hS : (lam : ℝ) / 8 ≤ (S.card : ℝ))
    {F : SPFormula K N} (hF : F.IsSetMultilinear blk S) (hF1 : F.productDepth ≤ 1) :
    relRank blk (wordPos w ∩ S) (wordNeg w ∩ S) F.polynomial ≤
      (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) := by
  refine (relRank_le_depth_one hblk hw hF hF1).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlam : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
  nlinarith

/-- Unified induction engine for Lemma 7 given a family of subset imbalance bounds up to `δ`. -/
private theorem relRank_le_of_imbalance {K : Type*} [Field K] {N d k lam δ : ℕ}
    (hlam : 3 ≤ lam) (hδ1 : 1 ≤ δ)
    {blk : Fin N → Fin d} {w : Fin d → ℤ}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ (w i).natAbs)
    (hw_half : ∀ i, (k : ℝ) / 2 ≤ ((w i).natAbs : ℝ))
    (himb : ∀ δ', 2 ≤ δ' → δ' ≤ δ → ∀ T : Finset (Fin d),
      (T.card : ℝ) < (lam : ℝ) ^ fibGap (δ' - 1) / 8 →
      (T.card : ℝ) * (k : ℝ) / (16 * (lam : ℝ) ^ (fibGap δ' - 1)) ≤
        ((∑ i ∈ T, w i).natAbs : ℝ))
    {S : Finset (Fin d)} (hS : (lam : ℝ) ^ fibGap δ / 8 ≤ (S.card : ℝ))
    {F : SPFormula K N} (hF : F.IsSetMultilinear blk S) (hFδ : F.productDepth ≤ δ) :
    relRank blk (wordPos w ∩ S) (wordNeg w ∩ S) F.polynomial ≤
      (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) := by
  induction δ, hδ1 using Nat.le_induction generalizing S F with
  | base =>
    rw [fibGap_one, pow_one] at hS
    exact lemma7_relRank_le_one hblk hw_half hS hF hFδ
  | succ δ hδ ih =>
    have ih' : ∀ {S' : Finset (Fin d)} {F' : SPFormula K N},
        (lam : ℝ) ^ fibGap δ / 8 ≤ (S'.card : ℝ) →
        F'.IsSetMultilinear blk S' → F'.productDepth ≤ δ →
        relRank blk (wordPos w ∩ S') (wordNeg w ∩ S') F'.polynomial ≤
          (F'.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) :=
      fun hS' hF' hF'δ => ih (fun δ' h2 hle => himb δ' h2 (by omega)) hS' hF' hF'δ
    let β : Finset (Fin d) → ℝ := fun U =>
      if (lam : ℝ) ^ fibGap (δ + 1) / 8 ≤ (U.card : ℝ) then
        (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256)
      else 1
    have hβ_nn : ∀ U, 0 ≤ β U := fun U => by dsimp only [β]; split_ifs <;> positivity
    have hnode (G : SPFormula K N) : (1 : ℝ) ≤ (G.nodeCount : ℝ) := by
      exact_mod_cast Cslib.Circuits.Formula.nodeCount_pos G
    have hpow_gt : (1 : ℝ) < (lam : ℝ) ^ fibGap (δ + 1) / 8 := by
      have hgap2 : 2 ≤ fibGap (δ + 1) := by
        have := fibGap_mono (show 2 ≤ δ + 1 by omega); rwa [fibGap_two] at this
      have h9 : (9 : ℝ) ≤ (lam : ℝ) ^ fibGap (δ + 1) := by
        calc (9 : ℝ) = 3 ^ 2 := by norm_num
          _ ≤ (lam : ℝ) ^ 2 := by gcongr; exact_mod_cast hlam
          _ ≤ (lam : ℝ) ^ fibGap (δ + 1) :=
              pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ lam by omega)) hgap2
      linarith
    have hmain := SPFormula.relRank_polynomial_le_nodeCount_mul (wordPos w) (wordNeg w) (δ + 1)
      β hβ_nn ?_ ?_ hF hFδ
    · simpa only [β, hS, ↓reduceIte] using hmain
    · intro U hU f
      have hnot : ¬ ((lam : ℝ) ^ fibGap (δ + 1) / 8 ≤ (U.card : ℝ)) := by
        have hU1 : (U.card : ℝ) ≤ 1 := by exact_mod_cast hU
        linarith
      simp only [β, hnot, ↓reduceIte]
      exact relRank_le_one blk _ _ f
    · intro m G T hT hG hGΔ
      set U := Finset.univ.biUnion T
      dsimp only [β]
      split_ifs with hU_ge
      · rw [SPFormula.polynomial_mul]
        have hGp : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            IsSetMultilinear blk (T j) (G j).polynomial :=
          fun j _ => (hG j).isSetMultilinear_polynomial
        have hdisj := hT.set_pairwise (↑(Finset.univ : Finset (Fin m)))
        by_cases hbig : ∃ j, (lam : ℝ) ^ fibGap δ / 8 ≤ ((T j).card : ℝ)
        · obtain ⟨j, hj⟩ := hbig
          refine (relRank_prod_le_of_mem _ _ T _ hdisj hGp (Finset.mem_univ j)).trans ?_
          refine (ih' hj (hG j) (Nat.lt_succ_iff.mp (hGΔ j))).trans ?_
          have hnc : ((G j).nodeCount : ℝ) ≤ ((SPFormula.mul G).nodeCount : ℝ) := by
            exact_mod_cast SPFormula.nodeCount_le_nodeCount_mul G j
          exact mul_le_mul_of_nonneg_right hnc (by positivity)
        · push Not at hbig
          have hfac : ∀ j ∈ (Finset.univ : Finset (Fin m)),
              relRank blk (wordPos w ∩ T j) (wordNeg w ∩ T j) (G j).polynomial ≤
                (2 : ℝ) ^ (-((T j).card : ℝ) *
                  ((k : ℝ) / (32 * (lam : ℝ) ^ (fibGap (δ + 1) - 1)))) := by
            intro j _
            refine (relRank_le_two_rpow_abs_sum w hblk (T j) (G j).polynomial).trans
              (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
            have hj := himb (δ + 1) (by omega) le_rfl (T j) (by simpa using hbig j)
            rw [natAbs_sum_cast_eq] at hj
            have heq : ((T j).card : ℝ) * (k : ℝ) / (16 * (lam : ℝ) ^ (fibGap (δ + 1) - 1)) / 2 =
                ((T j).card : ℝ) * ((k : ℝ) / (32 * (lam : ℝ) ^ (fibGap (δ + 1) - 1))) := by ring
            linarith
          have hprod := relRank_prod_le_two_rpow (wordPos w) (wordNeg w) Finset.univ T
            (fun j => (G j).polynomial) hdisj hGp
            ((k : ℝ) / (32 * (lam : ℝ) ^ (fibGap (δ + 1) - 1)))
            (fun j hj => (hfac j hj).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring)))
          refine hprod.trans ?_
          have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
          have hpow_pos : (0 : ℝ) < (lam : ℝ) ^ (fibGap (δ + 1) - 1) := by positivity
          have hgap_pos : 1 ≤ fibGap (δ + 1) := fibGap_pos (by omega)
          have hpow_split : (lam : ℝ) ^ fibGap (δ + 1) =
              (lam : ℝ) * (lam : ℝ) ^ (fibGap (δ + 1) - 1) := by
            conv_lhs => rw [show fibGap (δ + 1) = (fibGap (δ + 1) - 1) + 1 from by omega, pow_succ]
            ring
          have hexp : -((U.card : ℝ) * ((k : ℝ) / (32 * (lam : ℝ) ^ (fibGap (δ + 1) - 1)))) ≤
              -((k : ℝ) * (lam : ℝ)) / 256 := by
            have h1 : ((lam : ℝ) ^ fibGap (δ + 1) / 8) *
                ((k : ℝ) / (32 * (lam : ℝ) ^ (fibGap (δ + 1) - 1))) =
                (k : ℝ) * (lam : ℝ) / 256 := by
              rw [hpow_split]; field_simp [hpow_pos.ne']; ring
            have h2 : ((lam : ℝ) ^ fibGap (δ + 1) / 8) *
                ((k : ℝ) / (32 * (lam : ℝ) ^ (fibGap (δ + 1) - 1))) ≤
                (U.card : ℝ) * ((k : ℝ) / (32 * (lam : ℝ) ^ (fibGap (δ + 1) - 1))) :=
              mul_le_mul_of_nonneg_right hU_ge (by positivity)
            linarith
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans
            (le_mul_of_one_le_left (by positivity) (hnode _))
      · rw [mul_one]
        exact (relRank_le_one blk _ _ _).trans (hnode _)

private theorem two_value_half_bound {d k p q : ℕ} (hpq : 2 * p ≤ q) (hk : q ∣ k)
    {w : Fin d → ℤ}
    (hw : ∀ i, w i = (k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ) ∨ w i = -(k : ℤ)) :
    ∀ i, (k : ℝ) / 2 ≤ ((w i).natAbs : ℝ) := by
  intro i
  rcases hw i with hi | hi
  · rw [hi]
    have hmul : 2 * (p * (k / q)) ≤ k := by
      calc 2 * (p * (k / q)) = (2 * p) * (k / q) := by ring
        _ ≤ q * (k / q) := Nat.mul_le_mul_right _ hpq
        _ = k := Nat.mul_div_cancel' hk
    have hnonneg : (0 : ℤ) ≤ (k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ) := by
      have : ((p * (k / q) : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast (show p * (k / q) ≤ k by omega)
      rw [Nat.cast_mul] at this; linarith
    have h2 : (k : ℤ) ≤ 2 * ((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)) := by
      have : ((2 * (p * (k / q)) : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hmul
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this; linarith
    have hnat : ((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)).natAbs * 2 ≥ k := by
      have habs : (((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)).natAbs : ℤ) =
          (k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ) := Int.natAbs_of_nonneg hnonneg
      omega
    have hreal : (k : ℝ) ≤ ((((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)).natAbs : ℕ) : ℝ) * 2 := by
      exact_mod_cast hnat
    linarith
  · rw [hi, Int.natAbs_neg, Int.natAbs_natCast]
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith

/-- **Lemma 7 (`Δ = 2`)**: For `λ ≥ 3`, `λ ∣ k`, `1 ≤ δ ≤ 2`, and a word `w` over
`{k - k/λ, -k}`, any set-multilinear formula of product-depth `≤ δ` on `S` with
`|S| ≥ λ^{G(δ)} / 8` satisfies `relrk_{w|S}(F) ≤ nodeCount(F) · 2^{-k λ / 256}`. -/
theorem lemma7_relRank_le_two {K : Type*} [Field K] {N d k lam δ : ℕ}
    (hlam : 3 ≤ lam) (hk : lam ∣ k) (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ 2)
    {blk : Fin N → Fin d} {w : Fin d → ℤ}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ (w i).natAbs)
    (hw : ∀ i, w i = (k : ℤ) - ((k / lam : ℕ) : ℤ) ∨ w i = -(k : ℤ))
    {S : Finset (Fin d)} (hS : (lam : ℝ) ^ fibGap δ / 8 ≤ (S.card : ℝ))
    {F : SPFormula K N} (hF : F.IsSetMultilinear blk S) (hFδ : F.productDepth ≤ δ) :
    relRank blk (wordPos w ∩ S) (wordNeg w ∩ S) F.polynomial ≤
      (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) := by
  have hw' : ∀ i, w i = (k : ℤ) - ((1 : ℕ) : ℤ) * ((k / lam : ℕ) : ℤ) ∨ w i = -(k : ℤ) := by
    simpa only [Nat.cast_one, one_mul] using hw
  have hw_half := two_value_half_bound (p := 1) (q := lam) (by omega) hk hw'
  refine relRank_le_of_imbalance hlam hδ1 hblk hw_half ?_ hS hF hFδ
  intro δ' h2 hle T hT
  have hδ'_eq : δ' = 2 := by omega
  subst hδ'_eq
  rw [show (2 : ℕ) - 1 = 1 from rfl, fibGap_one, pow_one] at hT
  exact lbWord_subset_imbalance_two hlam hk hw hT

/-- **Lemma 7 (general `Δ ≥ 3`)**: For `Δ ≥ 3`, `λ ≥ 3`, `q = lbParamQ Δ λ ∣ k`, `1 ≤ δ ≤ Δ`,
and any word `w` over `{(1 - p/q) k, -k}`, every syntactically set-multilinear formula `F` of
product-depth `≤ δ` on `S` with `|S| ≥ λ^{G(δ)} / 8` satisfies
`relrk_{w|S}(F) ≤ nodeCount(F) · 2^{-k λ / 256}`. -/
theorem lemma7_relRank_le {K : Type*} [Field K] {N d k Δ lam δ : ℕ}
    (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) (hk : lbParamQ Δ lam ∣ k) (hδ1 : 1 ≤ δ) (hδΔ : δ ≤ Δ)
    {blk : Fin N → Fin d} {w : Fin d → ℤ}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ (w i).natAbs)
    (hw : ∀ i, w i = (k : ℤ) - (lbParamP Δ lam : ℤ) * ((k / lbParamQ Δ lam : ℕ) : ℤ) ∨
      w i = -(k : ℤ))
    {S : Finset (Fin d)} (hS : (lam : ℝ) ^ fibGap δ / 8 ≤ (S.card : ℝ))
    {F : SPFormula K N} (hF : F.IsSetMultilinear blk S) (hFδ : F.productDepth ≤ δ) :
    relRank blk (wordPos w ∩ S) (wordNeg w ∩ S) F.polynomial ≤
      (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) := by
  have hw_half := two_value_half_bound (lbParamP_le_lbParamQ hΔ hlam) hk hw
  refine relRank_le_of_imbalance hlam hδ1 hblk hw_half ?_ hS hF hFδ
  intro δ' h2 hle T hT
  exact lbWord_subset_imbalance hΔ hlam hk h2 (hle.trans hδΔ) hw hT

end Lemma7

/-! ### Part 2: Theorem 2 — Set-Multilinear Formula and Circuit Lower Bounds -/

section Theorem2

private theorem floor_muExp_pow_le {Δ d : ℕ} (hΔ : 1 ≤ Δ) :
    Nat.floor ((d : ℝ) ^ muExp Δ) ^ fibGap Δ ≤ d := by
  set lam := Nat.floor ((d : ℝ) ^ muExp Δ)
  have hle : (lam : ℝ) ≤ (d : ℝ) ^ muExp Δ := Nat.floor_le (by positivity)
  have hpow : ((lam ^ fibGap Δ : ℕ) : ℝ) ≤ (d : ℝ) := by
    rw [Nat.cast_pow]
    calc (lam : ℝ) ^ fibGap Δ ≤ ((d : ℝ) ^ muExp Δ) ^ fibGap Δ := by gcongr
      _ = (d : ℝ) ^ (muExp Δ * (fibGap Δ : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = (d : ℝ) ^ (1 : ℝ) := by
          congr 1; rw [muExp_eq]
          have hpos : (0 : ℝ) < (fibGap Δ : ℝ) := by exact_mod_cast fibGap_pos hΔ
          field_simp [hpos.ne']
      _ = (d : ℝ) := Real.rpow_one _
  exact_mod_cast hpow

private theorem isUnbiased_lbWord {p q k d : ℕ} (hpq : p ≤ q) (hk : q ∣ k) :
    IsUnbiased (lbWord p q k d) k := by
  rw [lbWord_eq]
  refine isUnbiased_greedyWord ?_ ?_
  · have hmul : p * (k / q) ≤ k :=
      (Nat.mul_le_mul_right _ hpq).trans_eq (Nat.mul_div_cancel' hk)
    have : ((p * (k / q) : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hmul
    rw [Nat.cast_mul] at this; linarith
  · have : (0 : ℤ) ≤ (p : ℤ) * ((k / q : ℕ) : ℤ) := by positivity
    linarith

private theorem exists_mult_in_half_interval {q L : ℕ} (hq : 1 ≤ q) (h2q : 2 * q ≤ L) :
    ∃ k : ℕ, q ∣ k ∧ L ≤ 2 * k ∧ k ≤ L := by
  refine ⟨(L / q) * q, dvd_mul_left q (L / q), ?_, Nat.div_mul_le_self L q⟩
  have hlt : L < (L / q + 1) * q := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ L (by omega)
  have hadd : (L / q + 1) * q = (L / q) * q + q := by ring
  omega

/-- Conversion from `(d : ℝ) ≤ Real.logb 2 n / 4` to `4 * d ≤ Nat.log 2 n`. -/
theorem nat_log_ge_of_le_logb_div_four {n d : ℕ} [NeZero n]
    (h : (d : ℝ) ≤ Real.logb 2 (n : ℝ) / 4) : 4 * d ≤ Nat.log 2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have hlog_lt : Real.logb 2 (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hn_pos, Real.rpow_natCast]
    exact hlt
  have h4d_lt : ((4 * d : ℕ) : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have : ((4 * d : ℕ) : ℝ) = 4 * (d : ℝ) := by push_cast; rfl
    linarith
  have hnat : 4 * d < Nat.log 2 n + 1 := by exact_mod_cast h4d_lt
  omega

/-- Conversion from `(d : ℝ) ≤ Real.log n / 4` to `4 * d ≤ Nat.log 2 n`. -/
theorem nat_log_ge_of_le_log_div_four {n d : ℕ} [NeZero n]
    (h : (d : ℝ) ≤ Real.log (n : ℝ) / 4) : 4 * d ≤ Nat.log 2 n := by
  refine nat_log_ge_of_le_logb_div_four (h.trans ?_)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)
    linarith
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [Real.logb]
  have : Real.log (n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    le_div_iff₀ hlog2_pos |>.mpr (mul_le_of_le_one_right hlogn_nn hlog2_le)
  linarith

/-- **Theorem 2 (explicit formula lower bound)**: Over any field `K`, for `1 ≤ Δ`, `1 ≤ d`,
`2 * d ≤ Nat.log 2 n`, and `λ := ⌊d^{μ(Δ)}⌋ ≥ 3`, every syntactically set-multilinear formula
of product-depth `≤ Δ` computing `IMM_{n, d}` satisfies
`2 ^ ((⌊log₂ n⌋ / 2) * (λ / 256 - 1 / 2)) ≤ F.nodeCount`. -/
theorem theorem2_setMultilinear_formula_lower_bound {K : Type*} [Field K] {n d N Δ : ℕ} [NeZero n]
    (hΔ : 1 ≤ Δ) (hL : 2 * d ≤ Nat.log 2 n)
    (hlam : 3 ≤ Nat.floor ((d : ℝ) ^ muExp Δ))
    (e : Fin N → Fin d × Fin n × Fin n) {F : SPFormula K N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ (((Nat.log 2 n : ℝ) / 2) * ((Nat.floor ((d : ℝ) ^ muExp Δ) : ℝ) / 256 - 1 / 2)) ≤
      (F.nodeCount : ℝ) := by
  set lam := Nat.floor ((d : ℝ) ^ muExp Δ)
  set L := Nat.log 2 n
  by_cases hlam128 : lam < 128
  · have hlexp : ((L : ℝ) / 2) * ((lam : ℝ) / 256 - 1 / 2) ≤ 0 := by
      have hlam_r : (lam : ℝ) ≤ 128 := by exact_mod_cast hlam128.le
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hL_nn (by linarith)
    have hle1 : (2 : ℝ) ^ (((L : ℝ) / 2) * ((lam : ℝ) / 256 - 1 / 2)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hlexp).trans_eq (Real.rpow_zero 2)
    have hnode : (1 : ℝ) ≤ (F.nodeCount : ℝ) := by
      exact_mod_cast Cslib.Circuits.Formula.nodeCount_pos F
    exact hle1.trans hnode
  · have hlam_ge : 128 ≤ lam := Nat.le_of_not_lt hlam128
    have hlam_pow_le_d : lam ^ fibGap Δ ≤ d := floor_muExp_pow_le hΔ
    have hS_univ : (lam : ℝ) ^ fibGap Δ / 8 ≤ ((Finset.univ : Finset (Fin d)).card : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h1 : (lam : ℝ) ^ fibGap Δ ≤ (d : ℝ) := by exact_mod_cast hlam_pow_le_d
      have hnn : (0 : ℝ) ≤ (lam : ℝ) ^ fibGap Δ := by positivity
      linarith
    -- Pick `(p, q)` depending on `Δ` (`Δ = 1`, `Δ = 2`, or `Δ ≥ 3`)
    have hcore : ∃ k : ℕ, L ≤ 2 * k ∧
        (2 : ℝ) ^ ((k : ℝ) * ((lam : ℝ) / 256 - 1 / 2)) ≤ (F.nodeCount : ℝ) := by
      -- Helper to conclude once we have `k, w` with unbiasedness and Lemma 7 bound
      have finish : ∀ (k : ℕ) (w : Fin d → ℤ), L ≤ 2 * k → k ≤ L → IsUnbiased w k →
          (∀ (M : ℕ) (blk' : Fin M → Fin d) (G : SPFormula K M),
            (∀ i, Fintype.card {x // blk' x = i} = 2 ^ (w i).natAbs) →
            G.IsSetMultilinear blk' Finset.univ → G.productDepth ≤ Δ →
            relRank blk' (wordPos w ∩ Finset.univ) (wordNeg w ∩ Finset.univ) G.polynomial ≤
              (G.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256)) →
          ∃ k' : ℕ, L ≤ 2 * k' ∧
            (2 : ℝ) ^ ((k' : ℝ) * ((lam : ℝ) / 256 - 1 / 2)) ≤ (F.nodeCount : ℝ) := by
        intro k w hLk hkL hunb hlem7
        have hn : 2 ^ k ≤ n :=
          (Nat.pow_le_pow_right two_pos hkL).trans (Nat.pow_log_le_self 2 (NeZero.ne n))
        obtain ⟨f, G, hG, hGΔ, hGnc, hGP, hrk⟩ :=
          lemma5_wordPoly_of_imm hunb hn e hF hFΔ hFP
        have hblk : ∀ i, Fintype.card {x // (f.symm x).1 = i} = 2 ^ (w i).natAbs := by
          intro i
          rw [Fintype.card_congr
            ((f.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)),
            Fintype.card_fin]
        have hup := hlem7 _ _ G hblk hG hGΔ
        rw [Finset.inter_univ, Finset.inter_univ, hGP,
          relRank_rename (blk := Sigma.fst) f (fun _ => by simp), hGnc] at hup
        have hchain : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
            (F.nodeCount : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) := hrk.trans hup
        have hsplit : (2 : ℝ) ^ ((k : ℝ) * ((lam : ℝ) / 256 - 1 / 2)) *
            (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * (lam : ℝ)) / 256) :=
          Real.rpow_pos_of_pos two_pos _
        exact ⟨k, hLk, le_of_mul_le_mul_right (hsplit.trans_le hchain) hpos⟩
      rcases lt_or_ge Δ 3 with hΔlt | hΔ3
      · interval_cases Δ
        · -- Case `Δ = 1`: `p = 0, q = 1, k = L`
          refine finish L (lbWord 0 1 L d) (by omega) le_rfl
            (isUnbiased_lbWord (by omega) (one_dvd L)) ?_
          intro M blk' G hblk hG hG1
          have hw_half : ∀ i, (L : ℝ) / 2 ≤ ((lbWord 0 1 L d i).natAbs : ℝ) := by
            refine two_value_half_bound (p := 0) (q := 1) (by omega) (one_dvd L) fun i => ?_
            exact greedyWord_eq_or _ _ i
          rw [fibGap_one, pow_one] at hS_univ
          exact lemma7_relRank_le_one hblk hw_half hS_univ hG hG1
        · -- Case `Δ = 2`: `p = 1, q = lam`
          have hq_le_d : lam ≤ d := by
            have : lam ≤ lam ^ 2 := Nat.le_self_pow (by decide) lam
            exact this.trans (by simpa using hlam_pow_le_d)
          obtain ⟨k, hk_dvd, hLk, hkL⟩ :=
            exists_mult_in_half_interval (L := L) (by omega : 1 ≤ lam) (by omega)
          refine finish k (lbWord 1 lam k d) hLk hkL
            (isUnbiased_lbWord (by omega) hk_dvd) ?_
          intro M blk' G hblk hG hG2
          have hw : ∀ i, lbWord 1 lam k d i = (k : ℤ) - ((k / lam : ℕ) : ℤ) ∨
              lbWord 1 lam k d i = -(k : ℤ) := fun i => by
            simpa only [lbWord_eq, Nat.cast_one, one_mul] using greedyWord_eq_or _ _ i
          exact lemma7_relRank_le_two hlam hk_dvd (by omega) le_rfl hblk hw hS_univ hG hG2
      · -- Case `Δ ≥ 3`: `p = lbParamP Δ lam, q = lbParamQ Δ lam`
        have hq_pos : 1 ≤ lbParamQ Δ lam := by
          have := (lbParamQ_bounds hΔ3 hlam).1
          have := lbCoeffAbs_pos hΔ3 hlam (show 0 ≤ Δ - 2 by omega)
          nlinarith
        have hq_le_d : lbParamQ Δ lam ≤ d := (lbParamQ_le_pow hΔ3 hlam).trans hlam_pow_le_d
        obtain ⟨k, hk_dvd, hLk, hkL⟩ := exists_mult_in_half_interval (L := L) hq_pos (by omega)
        have hp_le_q : lbParamP Δ lam ≤ lbParamQ Δ lam := by
          have := lbParamP_le_lbParamQ hΔ3 hlam; omega
        refine finish k (lbWord (lbParamP Δ lam) (lbParamQ Δ lam) k d) hLk hkL
          (isUnbiased_lbWord hp_le_q hk_dvd) ?_
        intro M blk' G hblk hG hGΔ
        have hw : ∀ i, lbWord (lbParamP Δ lam) (lbParamQ Δ lam) k d i =
            (k : ℤ) - (lbParamP Δ lam : ℤ) * ((k / lbParamQ Δ lam : ℕ) : ℤ) ∨
            lbWord (lbParamP Δ lam) (lbParamQ Δ lam) k d i = -(k : ℤ) :=
          fun i => greedyWord_eq_or _ _ i
        exact lemma7_relRank_le hΔ3 hlam hk_dvd hΔ le_rfl hblk hw hS_univ hG hGΔ
    obtain ⟨k, hLk, hbound⟩ := hcore
    have hL2k : (L : ℝ) / 2 ≤ (k : ℝ) := by
      have : (L : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hLk
      linarith
    have hcoeff_nn : 0 ≤ (lam : ℝ) / 256 - 1 / 2 := by
      have : (128 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right hL2k hcoeff_nn)).trans hbound

/-- **Theorem 2 (formula bound in terms of `n`)**: Under `1 ≤ Δ`, `1 ≤ d`, `16 ≤ n`,
`2 * d ≤ Nat.log 2 n`, and `3 ≤ ⌊d^{μ(Δ)}⌋`, every syntactically set-multilinear formula `F` of
product-depth `≤ Δ` computing `IMM_{n, d}` satisfies
`n ^ (d^{μ(Δ)} / 2048 - 1) ≤ F.nodeCount`. -/
theorem theorem2_setMultilinear_formula_lower_bound_n {K : Type*} [Field K] {n d N Δ : ℕ}
    [NeZero n] (hΔ : 1 ≤ Δ) (hn : 16 ≤ n) (hL : 2 * d ≤ Nat.log 2 n)
    (hlam : 3 ≤ Nat.floor ((d : ℝ) ^ muExp Δ))
    (e : Fin N → Fin d × Fin n × Fin n) {F : SPFormula K N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    (n : ℝ) ^ ((d : ℝ) ^ muExp Δ / 2048 - 1) ≤ (F.nodeCount : ℝ) := by
  set D := (d : ℝ) ^ muExp Δ
  set lam := Nat.floor D
  set L := Nat.log 2 n
  by_cases hE : D / 2048 - 1 ≤ 0
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hle1 : (n : ℝ) ^ (D / 2048 - 1) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hn1 hE).trans_eq (Real.rpow_zero _)
    have hnode : (1 : ℝ) ≤ (F.nodeCount : ℝ) := by
      exact_mod_cast Cslib.Circuits.Formula.nodeCount_pos F
    exact hle1.trans hnode
  · have hE_pos : 0 < D / 2048 - 1 := not_le.mp hE
    have hbase := theorem2_setMultilinear_formula_lower_bound hΔ hL hlam e hF hFΔ hFP
    have hL1 : 1 ≤ L := by
      have : 4 ≤ L := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
      omega
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((2 * L : ℕ) : ℝ) := by
      have h1 : n ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self one_lt_two n).le
      have h2 : 2 ^ (L + 1) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right two_pos (by omega)
      rw [Real.rpow_natCast]
      exact_mod_cast h1.trans h2
    have hlam_gt : D - 1 < (lam : ℝ) := Nat.sub_one_lt_floor D
    have hexp : 2 * (L : ℝ) * (D / 2048 - 1) ≤ ((L : ℝ) / 2) * ((lam : ℝ) / 256 - 1 / 2) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hinner : 4 * (D / 2048 - 1) ≤ (lam : ℝ) / 256 - 1 / 2 := by
        have hD_nn : 0 ≤ D := by positivity
        linarith
      nlinarith
    calc (n : ℝ) ^ (D / 2048 - 1)
        ≤ ((2 : ℝ) ^ ((2 * L : ℕ) : ℝ)) ^ (D / 2048 - 1) :=
          Real.rpow_le_rpow (by positivity) hn_le hE_pos.le
      _ = (2 : ℝ) ^ (2 * (L : ℝ) * (D / 2048 - 1)) := by
          rw [← Real.rpow_mul zero_le_two]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (((L : ℝ) / 2) * ((lam : ℝ) / 256 - 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ ≤ (F.nodeCount : ℝ) := hbase

/-- **Theorem 2 (explicit simple set-multilinear circuit lower bound)**: Combining the formula
bound with `SPCircuit.nodeCount_toSPFormula_le`. -/
theorem theorem2_setMultilinear_circuit_lower_bound_explicit {K : Type*} [Field K] {n d N Δ : ℕ}
    [NeZero n] (hΔ : 1 ≤ Δ) (hL : 2 * d ≤ Nat.log 2 n)
    (hlam : 3 ≤ Nat.floor ((d : ℝ) ^ muExp Δ))
    (e : Fin N → Fin d × Fin n × Fin n) {C : SPCircuit K N}
    (hC : C.IsSimple)
    (hCSM : C.toSPFormula.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hCΔ : C.productDepth ≤ Δ) (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ (((Nat.log 2 n : ℝ) / 2) * ((Nat.floor ((d : ℝ) ^ muExp Δ) : ℝ) / 256 - 1 / 2)) ≤
      ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
  have hF := theorem2_setMultilinear_formula_lower_bound hΔ hL hlam e hCSM
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rw [SPCircuit.polynomial_toSPFormula, hCP])
  refine hF.trans ?_
  have hnc : C.toSPFormula.nodeCount ≤ (C.size + N + 1) ^ (2 * Δ + 1) :=
    (SPCircuit.nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  exact_mod_cast hnc

/-- **Theorem 2 (set-multilinear circuit lower bound, `n^{Ω(d^{μ(Δ)} / Δ)}`)**: Over any field
`K`, for `1 ≤ Δ`, `16 ≤ n`, `4 * d ≤ Nat.log 2 n`, and `1024 ≤ d^{μ(Δ)}`, every simple
circuit `C` of product-depth `≤ Δ` whose unfolded formula is syntactically set-multilinear and
computes `IMM_{n, d}` satisfies `n ^ (d^{μ(Δ)} / (8192 * Δ)) ≤ C.size + N + 1`. -/
theorem theorem2_setMultilinear_circuit_lower_bound {K : Type*} [Field K] {n d N Δ : ℕ}
    [NeZero n] (hΔ : 1 ≤ Δ) (hn : 16 ≤ n) (hL : 4 * d ≤ Nat.log 2 n)
    (hD : 1024 ≤ (d : ℝ) ^ muExp Δ)
    (e : Fin N → Fin d × Fin n × Fin n) {C : SPCircuit K N}
    (hC : C.IsSimple)
    (hCSM : C.toSPFormula.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hCΔ : C.productDepth ≤ Δ) (hCP : rename e C.polynomial = imm K n d) :
    (n : ℝ) ^ ((d : ℝ) ^ muExp Δ / (8192 * (Δ : ℝ))) ≤ (C.size + N + 1 : ℝ) := by
  set D := (d : ℝ) ^ muExp Δ
  set lam := Nat.floor D
  set L := Nat.log 2 n
  have hlam : 3 ≤ lam := by
    have : 1024 ≤ lam := Nat.le_floor (by exact_mod_cast hD)
    omega
  have hexp_bound := theorem2_setMultilinear_circuit_lower_bound_explicit hΔ (by omega) hlam e
    hC hCSM hCΔ hCP
  have hlam_gt : D - 1 < (lam : ℝ) := Nat.sub_one_lt_floor D
  have hL1 : 1 ≤ L := by
    have : 4 ≤ L := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
    omega
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((2 * L : ℕ) : ℝ) := by
    have h1 : n ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self one_lt_two n).le
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right two_pos (by omega)
    rw [Real.rpow_natCast]
    exact_mod_cast h1.trans h2
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hpow_le : ((n : ℝ) ^ (D / (8192 * (Δ : ℝ)))) ^ (2 * Δ + 1) ≤
      ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have h2Δ1 : ((2 * Δ + 1 : ℕ) : ℝ) ≤ 3 * (Δ : ℝ) := by
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      push_cast; linarith
    have hexp1 : D / (8192 * (Δ : ℝ)) * ((2 * Δ + 1 : ℕ) : ℝ) ≤ D / 2048 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp2 : 2 * (L : ℝ) * (D / 2048) ≤ ((L : ℝ) / 2) * ((lam : ℝ) / 256 - 1 / 2) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hinner : D / 512 ≤ (lam : ℝ) / 256 - 1 / 2 := by linarith
      nlinarith
    calc ((n : ℝ) ^ (D / (8192 * (Δ : ℝ)))) ^ (2 * Δ + 1)
        = (n : ℝ) ^ (D / (8192 * (Δ : ℝ)) * ((2 * Δ + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ ≤ (n : ℝ) ^ (D / 2048) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hexp1
      _ ≤ ((2 : ℝ) ^ ((2 * L : ℕ) : ℝ)) ^ (D / 2048) :=
          Real.rpow_le_rpow (by positivity) hn_le (by positivity)
      _ = (2 : ℝ) ^ (2 * (L : ℝ) * (D / 2048)) := by
          rw [← Real.rpow_mul zero_le_two]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (((L : ℝ) / 2) * ((lam : ℝ) / 256 - 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp2
      _ ≤ ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := hexp_bound
  have hres := le_of_pow_le_pow_left₀ (by omega : 2 * Δ + 1 ≠ 0) (by positivity) hpow_le
  simpa only [Nat.cast_add, Nat.cast_one] using hres

private theorem isSetMultilinear_ofFinsupp {K : Type*} [Semiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {f : SPFormula K N →₀ K}
    (hf : ∀ H ∈ f.support, H.IsSetMultilinear blk S) :
    (SPFormula.ofFinsupp f).IsSetMultilinear blk S :=
  .add _ _ _ fun j => hf _ (f.support.equivFin.symm j).2

private theorem isSetMultilinear_linComb {K : Type*} [Semiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {F : SPFormula K N}
    (hF : F.IsSetMultilinear blk S) :
    ∀ H ∈ (SPFormula.linComb F).support, H.IsSetMultilinear blk S := by
  induction hF with
  | input i =>
    intro H hH
    have hmem := Finsupp.support_single_subset hH
    rw [Finset.mem_singleton] at hmem
    subst hmem; exact .input i
  | const a =>
    intro H hH
    have hmem := Finsupp.support_single_subset hH
    rw [Finset.mem_singleton] at hmem
    subst hmem; exact .const a
  | add c G S _ ih =>
    intro H hH
    rw [SPFormula.linComb_add, Finsupp.mem_support_iff] at hH
    have hsum_apply : ∀ {ι : Type} (s : Finset ι) (f : ι → SPFormula K N →₀ K),
        (∑ j ∈ s, f j) H = ∑ j ∈ s, f j H := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ihs => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ihs]
    rw [hsum_apply Finset.univ (fun j => c j • (G j).linComb)] at hH
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hH
    rw [Finsupp.smul_apply, smul_eq_mul] at hj
    exact ih j H (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj))
  | mul G T hT _ ih =>
    intro H hH
    rw [SPFormula.linComb_mul] at hH
    have hmem := Finsupp.support_single_subset hH
    rw [Finset.mem_singleton] at hmem
    subst hmem
    exact .mul _ T hT fun j => isSetMultilinear_ofFinsupp (ih j)

private theorem isSetMultilinear_flatten {K : Type*} [Semiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {F : SPFormula K N}
    (hF : F.IsSetMultilinear blk S) :
    (SPFormula.flatten F).IsSetMultilinear blk S :=
  isSetMultilinear_ofFinsupp (isSetMultilinear_linComb hF)

/-- **Unconditional non-vacuity of Theorem 2**: Concrete non-degenerate parameters
(`K = ℚ`, `Δ = 1`, `d = 1024`, `n = 2 ^ 4096`) and a simple syntactically set-multilinear
circuit (via `immFormula`) satisfying every hypothesis of both the formula and circuit forms of
Theorem 2 simultaneously. -/
theorem theorem2_nonvacuity :
    ∃ (Δ d n N : ℕ) (_ : NeZero n) (e : Fin N → Fin d × Fin n × Fin n) (C : SPCircuit ℚ N),
      1 ≤ Δ ∧ 1 ≤ d ∧ 16 ≤ n ∧ 4 * d ≤ Nat.log 2 n ∧ 1024 ≤ (d : ℝ) ^ muExp Δ ∧
      C.IsSimple ∧
      C.toSPFormula.IsSetMultilinear (fun v => (e v).1) Finset.univ ∧
      C.productDepth ≤ Δ ∧
      rename e C.polynomial = imm ℚ n d := by
  have haux : ∀ M : ℕ, M = 4096 →
      ∃ (Δ d n' N : ℕ) (_ : NeZero n') (e : Fin N → Fin d × Fin n' × Fin n') (C : SPCircuit ℚ N),
        1 ≤ Δ ∧ 1 ≤ d ∧ 16 ≤ n' ∧ 4 * d ≤ Nat.log 2 n' ∧ 1024 ≤ (d : ℝ) ^ muExp Δ ∧
        C.IsSimple ∧
        C.toSPFormula.IsSetMultilinear (fun v => (e v).1) Finset.univ ∧
        C.productDepth ≤ Δ ∧
        rename e C.polynomial = imm ℚ n' d := by
    intro M hM
    let n : ℕ := 2 ^ M
    have hne : NeZero n := ⟨pow_ne_zero M two_ne_zero⟩
    let F := immFormula ℚ n 1024
    let C : SPCircuit ℚ (1024 * (n * n)) := F.toCircuit
    refine ⟨1, 1024, n, 1024 * (n * n), hne, immVarEquiv n 1024, C,
      le_rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (show 16 = 2 ^ 4 by decide).trans_le (Nat.pow_le_pow_right two_pos (by rw [hM]; decide))
    · rw [show Nat.log 2 n = M from Nat.log_pow one_lt_two M, hM]
    · rw [muExp_eq, fibGap_one]; simp
    · exact SPCircuit.isSimple_toCircuit (isSimple_immFormula n 1024)
    · rw [SPCircuit.toSPFormula, Cslib.Circuits.Formula.toFormula_toCircuit]
      exact isSetMultilinear_flatten (isSetMultilinear_immFormula n)
    · exact (SPCircuit.productDepth_toCircuit_le F).trans (productDepth_immFormula_le n)
    · rw [SPCircuit.polynomial_toCircuit, rename_polynomial_immFormula]
  exact haux 4096 rfl

end Theorem2

/-! ### Part 3: Golden-Ratio Asymptotics and Theorem 1 (General Circuits) -/

section Theorem1

private theorem goldenRatio_lt_two : Real.goldenRatio < 2 := by
  rw [Real.goldenRatio]
  have h5 : √5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private theorem fibOffset_le_goldenRatio_pow_succ :
    ∀ n : ℕ, (fibOffset n : ℝ) ≤ Real.goldenRatio ^ (n + 1)
  | 0 => by
    rw [fibOffset_zero, pow_one, Nat.cast_one]
    exact Real.one_lt_goldenRatio.le
  | 1 => by
    rw [fibOffset_one, Nat.cast_ofNat, Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  | n + 2 => by
    rw [fibOffset_add_two, Nat.cast_add]
    have h0 := fibOffset_le_goldenRatio_pow_succ n
    have h1 := fibOffset_le_goldenRatio_pow_succ (n + 1)
    have hsq := Real.goldenRatio_sq
    calc (fibOffset n : ℝ) + (fibOffset (n + 1) : ℝ)
        ≤ Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ (n + 2) := add_le_add h0 h1
      _ = Real.goldenRatio ^ (n + 1) * (1 + Real.goldenRatio) := by rw [pow_succ]; ring
      _ = Real.goldenRatio ^ (n + 1) * Real.goldenRatio ^ 2 := by rw [hsq]; ring
      _ = Real.goldenRatio ^ (n + 3) := by rw [← pow_add]

/-- **Golden-ratio upper bound**: `F(n) ≤ φ ^ (n + 2)` for all `n`. -/
theorem fibOffset_le_goldenRatio_pow (n : ℕ) :
    (fibOffset n : ℝ) ≤ Real.goldenRatio ^ (n + 2) := by
  refine (fibOffset_le_goldenRatio_pow_succ n).trans ?_
  exact pow_le_pow_right₀ Real.one_lt_goldenRatio.le (Nat.le_succ _)

/-- **Golden-ratio lower bound**: `(1 / 2) * φ ^ n ≤ F(n)` for all `n`. -/
theorem half_goldenRatio_pow_le_fibOffset (n : ℕ) :
    (1 / 2 : ℝ) * Real.goldenRatio ^ n ≤ (fibOffset n : ℝ) := by
  suffices h : ∀ m : ℕ, Real.goldenRatio ^ m ≤ (fibOffset m : ℝ) by
    have hpos : (0 : ℝ) ≤ Real.goldenRatio ^ n := pow_nonneg Real.goldenRatio_pos.le n
    linarith [h n]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => rw [fibOffset_one, pow_one, Nat.cast_ofNat]; exact goldenRatio_lt_two.le
    | k + 2 =>
      rw [fibOffset_add_two, Nat.cast_add]
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have hsq := Real.goldenRatio_sq
      calc Real.goldenRatio ^ (k + 2)
          = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by rw [pow_add]
        _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
            rw [hsq, pow_succ]; ring
        _ ≤ (fibOffset k : ℝ) + (fibOffset (k + 1) : ℝ) := add_le_add h0 h1

/-- Strict exponential separation `F(n) < 2 ^ n` for all `n ≥ 2` (hence `F(2Δ) < 4^Δ` for `Δ ≥ 1`,
confirming the asymptotic improvement over LST21). -/
theorem fibOffset_lt_two_pow : ∀ {n : ℕ}, 2 ≤ n → fibOffset n < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
    have h0 := fibOffset_lt_two_pow (show 2 ≤ k + 2 by omega)
    have h1 := fibOffset_lt_two_pow (show 2 ≤ k + 3 by omega)
    rw [show k + 4 = (k + 2) + 2 from rfl, fibOffset_add_two,
      show k + 2 + 1 = k + 3 from rfl]
    have : 2 ^ ((k + 2) + 2) = 2 ^ (k + 3) + 2 ^ (k + 2) + 2 ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 from rfl, pow_add, pow_add]
      ring
    omega

/-- **Theorem 1 (explicit general formula lower bound)**: Over any field `K`, for `1 ≤ Δ`,
`1 ≤ d`, `2 * d ≤ Nat.log 2 n`, and `λ₂ := ⌊d^{μ(2Δ)}⌋ ≥ 3`, every general formula `F` of
product-depth `≤ Δ` computing `IMM_{n, d}` satisfies
`2 ^ ((⌊log₂ n⌋ / 2) * (λ₂ / 256 - 1 / 2)) ≤ smCost d ^ Δ * F.nodeCount`. -/
theorem theorem1_general_formula_lower_bound_explicit {K : Type*} [Field K] {n d N Δ : ℕ}
    [NeZero n] (hΔ : 1 ≤ Δ) (hL : 2 * d ≤ Nat.log 2 n)
    (hlam : 3 ≤ Nat.floor ((d : ℝ) ^ muExp (2 * Δ)))
    (e : Fin N → Fin d × Fin n × Fin n) {F : SPFormula K N}
    (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ (((Nat.log 2 n : ℝ) / 2) *
        ((Nat.floor ((d : ℝ) ^ muExp (2 * Δ)) : ℝ) / 256 - 1 / 2)) ≤
      (SPFormula.smCost d : ℝ) ^ Δ * (F.nodeCount : ℝ) := by
  classical
  set blk : Fin N → Fin d := fun v => (e v).1
  set G := SPFormula.smPart blk Finset.univ F
  have hGΔ : G.productDepth ≤ 2 * Δ :=
    (SPFormula.productDepth_smPart_le _ F).trans (Nat.mul_le_mul_left 2 hFΔ)
  have hGP : rename e G.polynomial = imm K n d := by
    rw [SPFormula.polynomial_smPart, rename_smProj (blk' := Prod.fst) e fun _ => rfl, hFP,
      smProj_imm]
  have hbound := theorem2_setMultilinear_formula_lower_bound (Δ := 2 * Δ) (by omega) hL hlam e
    (SPFormula.isSetMultilinear_smPart Finset.univ F) hGΔ hGP
  refine hbound.trans ?_
  have hnc : G.nodeCount ≤ SPFormula.smCost d ^ Δ * F.nodeCount :=
    (SPFormula.nodeCount_smPart_le _ F).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (SPFormula.one_le_smCost d) hFΔ))
  exact_mod_cast hnc

/-- **Theorem 1 (explicit general simple circuit lower bound)**: Over any field `K` (in particular
characteristic `0` or `> d`), every simple circuit `C` of product-depth `≤ Δ` computing
`IMM_{n, d}` satisfies
`2 ^ ((⌊log₂ n⌋ / 2) * (λ₂ / 256 - 1 / 2)) ≤ smCost d ^ Δ * (C.size + N + 1) ^ (2 Δ + 1)`. -/
theorem theorem1_general_circuit_lower_bound_explicit {K : Type*} [Field K] {n d N Δ : ℕ}
    [NeZero n] (hΔ : 1 ≤ Δ) (hL : 2 * d ≤ Nat.log 2 n)
    (hlam : 3 ≤ Nat.floor ((d : ℝ) ^ muExp (2 * Δ)))
    (e : Fin N → Fin d × Fin n × Fin n) {C : SPCircuit K N}
    (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ) (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ (((Nat.log 2 n : ℝ) / 2) *
        ((Nat.floor ((d : ℝ) ^ muExp (2 * Δ)) : ℝ) / 256 - 1 / 2)) ≤
      (SPFormula.smCost d : ℝ) ^ Δ * ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
  have hF := theorem1_general_formula_lower_bound_explicit hΔ hL hlam e
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rw [SPCircuit.polynomial_toSPFormula, hCP])
  refine hF.trans ?_
  have hnc : SPFormula.smCost d ^ Δ * C.toSPFormula.nodeCount ≤
      SPFormula.smCost d ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1) :=
    Nat.mul_le_mul_left _ ((SPCircuit.nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  exact_mod_cast hnc

/-- **Theorem 1 (general constant-depth circuit lower bound, `N^{Ω(d^{μ(2Δ)} / Δ)}`)**: Over any
field `K`, under the explicit quantitative `d = o(log N / log log N)` conditions
`4 * d ≤ Nat.log 2 n`, `smCost d ^ Δ ≤ n ^ (d^{μ(2Δ)} / 4096)`, and `1024 ≤ d^{μ(2Δ)}` with
`N = d * n ^ 2`, every simple circuit `C` of product-depth `≤ Δ` computing `IMM_{n, d}` satisfies
`N ^ (d^{μ(2Δ)} / (32768 * Δ)) ≤ C.size + N + 1`. -/
theorem theorem1_general_circuit_lower_bound {K : Type*} [Field K] {n d N Δ : ℕ} [NeZero n]
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (hn : 2 ≤ n) (hN : N = d * n ^ 2)
    (hL : 4 * d ≤ Nat.log 2 n)
    (hsm : (SPFormula.smCost d : ℝ) ^ Δ ≤ (n : ℝ) ^ ((d : ℝ) ^ muExp (2 * Δ) / 4096))
    (hD : 1024 ≤ (d : ℝ) ^ muExp (2 * Δ))
    (e : Fin N → Fin d × Fin n × Fin n) {C : SPCircuit K N}
    (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ) (hCP : rename e C.polynomial = imm K n d) :
    (N : ℝ) ^ ((d : ℝ) ^ muExp (2 * Δ) / (32768 * (Δ : ℝ))) ≤ (C.size + N + 1 : ℝ) := by
  set D := (d : ℝ) ^ muExp (2 * Δ)
  set lam2 := Nat.floor D
  set L := Nat.log 2 n
  have hlam : 3 ≤ lam2 := by
    have : 1024 ≤ lam2 := Nat.le_floor (by exact_mod_cast hD)
    omega
  have hexp_bound := theorem1_general_circuit_lower_bound_explicit hΔ (by omega) hlam e
    hC hCΔ hCP
  have hL4 : 4 ≤ L := by omega
  have hlam_gt : D - 1 < (lam2 : ℝ) := Nat.sub_one_lt_floor D
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2 * (L : ℝ)) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
    rw [← Real.rpow_natCast] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hLr : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    push_cast; linarith
  have hstep1 : (n : ℝ) ^ (D / 1536) ≤
      (SPFormula.smCost d : ℝ) ^ Δ * ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hexp : (3 : ℝ) / 2 * (L : ℝ) * (D / 1536) ≤
        ((L : ℝ) / 2) * ((lam2 : ℝ) / 256 - 1 / 2) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hinner : D / 512 ≤ (lam2 : ℝ) / 256 - 1 / 2 := by linarith
      nlinarith
    calc (n : ℝ) ^ (D / 1536)
        ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2 * (L : ℝ))) ^ (D / 1536) :=
          Real.rpow_le_rpow (by positivity) hn_le (by positivity)
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2 * (L : ℝ) * (D / 1536)) := by
          rw [← Real.rpow_mul zero_le_two]
      _ ≤ (2 : ℝ) ^ (((L : ℝ) / 2) * ((lam2 : ℝ) / 256 - 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ ≤ _ := hexp_bound
  have hstep2 : (n : ℝ) ^ (D / 3072) ≤ ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hsplit : (n : ℝ) ^ (D / 4096) * (n : ℝ) ^ (D / 3072) ≤ (n : ℝ) ^ (D / 1536) := by
      rw [← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have hD_nn : 0 ≤ D := by positivity
      linarith
    have hmul : (n : ℝ) ^ (D / 4096) * (n : ℝ) ^ (D / 3072) ≤
        (n : ℝ) ^ (D / 4096) * ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) :=
      hsplit.trans (hstep1.trans (mul_le_mul_of_nonneg_right hsm (by positivity)))
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hn_pos _)
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
    have hd_le_n : d ≤ n := (by omega : d ≤ L).trans (Nat.log_le_self 2 n)
    have hnat : N ≤ n ^ 3 := by
      rw [hN, show n ^ 3 = n * n ^ 2 from by ring]
      exact Nat.mul_le_mul_right (n ^ 2) hd_le_n
    exact_mod_cast hnat
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hpow_le : ((N : ℝ) ^ (D / (32768 * (Δ : ℝ)))) ^ (2 * Δ + 1) ≤
      ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have h2Δ1 : ((2 * Δ + 1 : ℕ) : ℝ) ≤ 3 * (Δ : ℝ) := by
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      push_cast; linarith
    have hexp_N : 3 * (D / (32768 * (Δ : ℝ)) * ((2 * Δ + 1 : ℕ) : ℝ)) ≤ D / 3072 := by
      have h9 : 3 * ((2 * Δ + 1 : ℕ) : ℝ) ≤ 9 * (Δ : ℝ) := by linarith
      have hmul : 3 * (D / (32768 * (Δ : ℝ)) * ((2 * Δ + 1 : ℕ) : ℝ)) =
          (3 * ((2 * Δ + 1 : ℕ) : ℝ)) * D / (32768 * (Δ : ℝ)) := by ring
      rw [hmul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ((N : ℝ) ^ (D / (32768 * (Δ : ℝ)))) ^ (2 * Δ + 1)
        = (N : ℝ) ^ (D / (32768 * (Δ : ℝ)) * ((2 * Δ + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ ≤ ((n : ℝ) ^ (3 : ℕ)) ^ (D / (32768 * (Δ : ℝ)) * ((2 * Δ + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hN_le (by positivity)
      _ = (n : ℝ) ^ (3 * (D / (32768 * (Δ : ℝ)) * ((2 * Δ + 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; rfl
      _ ≤ (n : ℝ) ^ (D / 3072) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_N
      _ ≤ ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := hstep2
  have hres := le_of_pow_le_pow_left₀ (by omega : 2 * Δ + 1 ≠ 0) (by positivity) hpow_le
  simpa only [Nat.cast_add, Nat.cast_one] using hres

private theorem log_smCost_le {d : ℕ} (hd : 2 ≤ d) :
    Real.log (SPFormula.smCost d : ℝ) ≤ 8 * (d : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) := by
  have hd1_ge : (3 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ d + 1 by omega)
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_pos : 0 < Real.log ((d + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hsm_eq : (SPFormula.smCost d : ℝ) =
      4 * (2 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ (d + 1) := by
    rw [SPFormula.smCost, SPFormula.gadgetCost]; push_cast; ring
  rw [hsm_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog2 : Real.log 2 ≤ Real.log ((d + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log ((d + 1 : ℕ) : ℝ) := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow, Nat.cast_ofNat]; linarith
  have hcast : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
  have hterm : ((d + 1 : ℕ) : ℝ) * (Real.log 2 + 2 * Real.log ((d + 1 : ℕ) : ℝ)) ≤
      (2 * (d : ℝ)) * (3 * Real.log ((d + 1 : ℕ) : ℝ)) := by
    nlinarith
  rw [Nat.cast_ofNat]
  nlinarith

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

/-- **Asymptotic bridge (`d = o(log N / log log N)`)**: For fixed `Δ ≥ 1`, any growing sequence
`d(n) → ∞` satisfying `d(n) * log(log(d(n) n²)) / log(d(n) n²) → 0` eventually satisfies every
quantitative hypothesis of `theorem1_general_circuit_lower_bound`. -/
theorem eventually_theorem1_conditions_of_little_o {Δ : ℕ} (hΔ : 1 ≤ Δ) (d : ℕ → ℕ)
    (hd_top : Tendsto d atTop atTop)
    (hlo : Tendsto (fun n =>
      (d n : ℝ) * Real.log (Real.log ((d n * n ^ 2 : ℕ) : ℝ)) /
        Real.log ((d n * n ^ 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      1 ≤ d n ∧ 2 ≤ n ∧ 4 * d n ≤ Nat.log 2 n ∧
      (SPFormula.smCost (d n) : ℝ) ^ Δ ≤ (n : ℝ) ^ ((d n : ℝ) ^ muExp (2 * Δ) / 4096) ∧
      1024 ≤ (d n : ℝ) ^ muExp (2 * Δ) := by
  let ε : ℝ := 1 / (96 * (Δ : ℝ) + 32)
  have hε_pos : 0 < ε := by positivity
  have hD_ev : ∀ᶠ n in atTop, max 2 (1024 ^ fibGap (2 * Δ)) ≤ d n :=
    hd_top.eventually (eventually_ge_atTop _)
  have hlo_ev : ∀ᶠ n in atTop,
      (d n : ℝ) * Real.log (Real.log ((d n * n ^ 2 : ℕ) : ℝ)) /
        Real.log ((d n * n ^ 2 : ℕ) : ℝ) < ε :=
    (tendsto_order.1 hlo).2 ε hε_pos
  filter_upwards [hD_ev, hlo_ev, eventually_ge_atTop 16] with n hd_ge hlt hn16
  have hd2 : 2 ≤ d n := (le_max_left _ _).trans hd_ge
  have hd1 : 1 ≤ d n := by omega
  have hd_pow : 1024 ^ fibGap (2 * Δ) ≤ d n := (le_max_right _ _).trans hd_ge
  have hD : 1024 ≤ (d n : ℝ) ^ muExp (2 * Δ) := by
    have hgap_ne : fibGap (2 * Δ) ≠ 0 := (fibGap_pos (by omega)).ne'
    have h1 : (1024 : ℝ) = ((1024 : ℝ) ^ fibGap (2 * Δ)) ^ ((fibGap (2 * Δ) : ℝ)⁻¹) :=
      (Real.pow_rpow_inv_natCast (by positivity) hgap_ne).symm
    rw [muExp_eq, one_div, h1]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd_pow) (by positivity)
  set N := d n * n ^ 2
  have hN_ge : (256 : ℝ) ≤ (N : ℝ) := by
    have : 256 ≤ N := by
      calc 256 = 1 * 16 ^ 2 := by decide
        _ ≤ d n * n ^ 2 := Nat.mul_le_mul hd1 (Nat.pow_le_pow_left hn16 2)
    exact_mod_cast this
  have hlogN_ge : Real.exp 1 < Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have hexp_e : Real.exp (Real.exp 1) < (256 : ℝ) := by
      have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr hexp1
      have h2 : Real.exp 3 < 256 := by
        rw [show (3 : ℝ) = 1 + 1 + 1 from by norm_num, Real.exp_add, Real.exp_add]
        have := Real.exp_one_lt_d9
        have := Real.exp_pos 1
        nlinarith
      exact h1.trans h2
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := (Real.exp_pos 1).trans hlogN_ge
  have hloglogN_gt : 1 < Real.log (Real.log (N : ℝ)) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_lt_log (Real.exp_pos 1) hlogN_ge
  have hd_mul_lt : (d n : ℝ) * Real.log (Real.log (N : ℝ)) < ε * Real.log (N : ℝ) :=
    (div_lt_iff₀ hlogN_pos).mp hlt
  have hd_lt_εlogN : (d n : ℝ) < ε * Real.log (N : ℝ) := by
    have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast (show 0 < d n by omega)
    nlinarith
  have hlogN_eq : Real.log (N : ℝ) = Real.log (d n : ℝ) + 2 * Real.log (n : ℝ) := by
    have hcast : (N : ℝ) = (d n : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
      dsimp only [N]; push_cast; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
  have hlogd_le : Real.log (d n : ℝ) ≤ (d n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d n : ℝ))
    linarith
  have hε_le : ε ≤ 1 / 32 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hd_le_logn4 : (d n : ℝ) ≤ Real.log (n : ℝ) / 4 := by
    have h1 : (d n : ℝ) < ε * ((d n : ℝ) + 2 * Real.log (n : ℝ)) := by
      have : Real.log (N : ℝ) ≤ (d n : ℝ) + 2 * Real.log (n : ℝ) := by linarith
      nlinarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith
  have : NeZero n := ⟨by omega⟩
  have h4d : 4 * d n ≤ Nat.log 2 n := nat_log_ge_of_le_log_div_four hd_le_logn4
  have hlogN_le_3logn : Real.log (N : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have hd_le_n : (d n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : d n ≤ Nat.log 2 n).trans (Nat.log_le_self 2 n)
    have : Real.log (d n : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hd_le_n
    linarith
  have hd1_le_logN : ((d n + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    have : ((d n + 1 : ℕ) : ℝ) ≤ 2 * (d n : ℝ) := by
      have : (2 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd2
      push_cast; linarith
    nlinarith
  have hlogd1_le : Real.log ((d n + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log (by positivity) hd1_le_logN
  have hsm : (SPFormula.smCost (d n) : ℝ) ^ Δ ≤
      (n : ℝ) ^ ((d n : ℝ) ^ muExp (2 * Δ) / 4096) := by
    have hsm_pos : (0 : ℝ) < (SPFormula.smCost (d n) : ℝ) ^ Δ := by
      have := SPFormula.one_le_smCost (d n)
      positivity
    rw [← Real.exp_log hsm_pos, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow]
    have hlog_sm := log_smCost_le hd2
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
    have h24 : 24 * (Δ : ℝ) * ε ≤ 1 / 4 := by
      dsimp only [ε]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hchain1 : (Δ : ℝ) * Real.log (SPFormula.smCost (d n) : ℝ) ≤
        8 * (Δ : ℝ) * ((d n : ℝ) * Real.log (Real.log (N : ℝ))) := by
      have h1 : Real.log (SPFormula.smCost (d n) : ℝ) ≤
          8 * (d n : ℝ) * Real.log (Real.log (N : ℝ)) :=
        hlog_sm.trans (mul_le_mul_of_nonneg_left hlogd1_le (by positivity))
      nlinarith
    have hchain2 : 8 * (Δ : ℝ) * ((d n : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        24 * (Δ : ℝ) * ε * Real.log (n : ℝ) := by
      have h1 : 8 * (Δ : ℝ) * ((d n : ℝ) * Real.log (Real.log (N : ℝ))) ≤
          8 * (Δ : ℝ) * (ε * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hd_mul_lt.le (by positivity)
      have h2 : 8 * (Δ : ℝ) * (ε * Real.log (N : ℝ)) ≤
          8 * (Δ : ℝ) * (ε * (3 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN_le_3logn hε_pos.le)
          (by positivity)
      linarith
    have hchain3 : 24 * (Δ : ℝ) * ε * Real.log (n : ℝ) ≤
        Real.log (n : ℝ) * ((d n : ℝ) ^ muExp (2 * Δ) / 4096) := by
      nlinarith
    exact hchain1.trans (hchain2.trans hchain3)
  exact ⟨hd1, by omega, h4d, hsm, hD⟩

/-- **Theorem 1 (asymptotic form for `d = o(log N / log log N)`)**: Over any field `K`, for any
fixed product-depth `Δ ≥ 1` and any growing `d(n) → ∞` with `d(n) = o(log N / log log N)`
(`N = d(n) n²`), eventually every simple circuit `C` of product-depth `≤ Δ` computing
`IMM_{n, d(n)}` satisfies `N ^ (d(n)^{μ(2Δ)} / (32768 * Δ)) ≤ C.size + N + 1`. -/
theorem theorem1_asymptotic_of_little_o (K : Type*) [Field K] {Δ : ℕ} (hΔ : 1 ≤ Δ) (d : ℕ → ℕ)
    (hd_top : Tendsto d atTop atTop)
    (hlo : Tendsto (fun n =>
      (d n : ℝ) * Real.log (Real.log ((d n * n ^ 2 : ℕ) : ℝ)) /
        Real.log ((d n * n ^ 2 : ℕ) : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ [NeZero n]
      (e : Fin (d n * n ^ 2) → Fin (d n) × Fin n × Fin n)
      (C : SPCircuit K (d n * n ^ 2)),
      C.IsSimple → C.productDepth ≤ Δ → rename e C.polynomial = imm K n (d n) →
      ((d n * n ^ 2 : ℕ) : ℝ) ^ ((d n : ℝ) ^ muExp (2 * Δ) / (32768 * (Δ : ℝ))) ≤
        (C.size + (d n * n ^ 2) + 1 : ℝ) := by
  filter_upwards [eventually_theorem1_conditions_of_little_o hΔ d hd_top hlo] with n hcond
  intro _ e C hC hCΔ hCP
  obtain ⟨hd1, hn2, h4d, hsm, hD⟩ := hcond
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    theorem1_general_circuit_lower_bound hΔ hd1 hn2 rfl h4d hsm hD e hC hCΔ hCP

/-- Quantitative exponential dominance in the Theorem 1 Remark regime: whenever
`Δ ≤ (1 / 4) * log_φ(log d)` and `d ≥ exp(1000²)`, both `1024 ≤ d^{μ(2Δ)}` and
`32768 * Δ * log(d + 1) ≤ d^{μ(2Δ)}` hold. -/
theorem remark_exp_bound {d Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hd_large : Real.exp ((1000 : ℝ) ^ 2) ≤ (d : ℝ))
    (hΔ_rem : (Δ : ℝ) ≤ (1 / 4) * Real.logb Real.goldenRatio (Real.log (d : ℝ))) :
    1024 ≤ (d : ℝ) ^ muExp (2 * Δ) ∧
      32768 * (Δ : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ muExp (2 * Δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := (Real.exp_pos _).trans_le hd_large
  have hlogd_ge : (1000 : ℝ) ^ 2 ≤ Real.log (d : ℝ) := by
    rw [Real.le_log_iff_exp_le hd_pos]; exact hd_large
  set u := Real.sqrt (Real.log (d : ℝ))
  have hu_ge : (1000 : ℝ) ≤ u := by
    rw [show (1000 : ℝ) = Real.sqrt ((1000 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hlogd_ge
  have hu_sq : u ^ 2 = Real.log (d : ℝ) := Real.sq_sqrt (by linarith)
  have hφ_gt : (3 / 2 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have h5 : (2 : ℝ) < √5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hlogφ_ge : (1 / 3 : ℝ) ≤ Real.log Real.goldenRatio := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 / 3)
    have h2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ from by norm_num, Real.log_inv]
    have h3 : Real.log (3 / 2 : ℝ) ≤ Real.log Real.goldenRatio :=
      Real.log_le_log (by positivity) hφ_gt.le
    linarith
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := by linarith
  -- Upper bound `φ^(2Δ) ≤ u`
  have hφ_pow_le : Real.goldenRatio ^ (2 * Δ) ≤ u := by
    have h4Δ : ((4 * Δ : ℕ) : ℝ) * Real.log Real.goldenRatio ≤ Real.log (Real.log (d : ℝ)) := by
      rw [Real.logb] at hΔ_rem
      have h1 : 4 * (Δ : ℝ) ≤ Real.log (Real.log (d : ℝ)) / Real.log Real.goldenRatio := by
        linarith
      have h2 := (le_div_iff₀ hlogφ_pos).mp h1
      push_cast; linarith
    have h4pow : Real.goldenRatio ^ (4 * Δ) ≤ u ^ 2 := by
      rw [hu_sq, ← Real.rpow_natCast, Real.rpow_def_of_pos Real.goldenRatio_pos]
      calc Real.exp (Real.log Real.goldenRatio * ((4 * Δ : ℕ) : ℝ))
          ≤ Real.exp (Real.log (Real.log (d : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.log (d : ℝ) := Real.exp_log (by linarith)
    have hsq_eq : (Real.goldenRatio ^ (2 * Δ)) ^ 2 = Real.goldenRatio ^ (4 * Δ) := by
      rw [← pow_mul]; congr 1; ring
    have hnn1 : 0 ≤ Real.goldenRatio ^ (2 * Δ) := pow_nonneg Real.goldenRatio_pos.le _
    nlinarith
  -- Lower bound `d^{μ(2Δ)} ≥ exp(u / 2)`
  have hgap_le : (fibGap (2 * Δ) : ℝ) ≤ 2 * u := by
    have h1 : (fibGap (2 * Δ) : ℝ) ≤ (fibOffset (2 * Δ) : ℝ) := by
      exact_mod_cast Nat.sub_le (fibOffset (2 * Δ)) 1
    have h2 := fibOffset_le_goldenRatio_pow_succ (2 * Δ)
    rw [pow_succ] at h2
    have h3 : Real.goldenRatio ^ (2 * Δ) * Real.goldenRatio ≤ 2 * u := by
      have hlt := goldenRatio_lt_two
      have hnn := pow_nonneg Real.goldenRatio_pos.le (2 * Δ)
      nlinarith
    exact h1.trans (h2.trans h3)
  have hgap_pos : (0 : ℝ) < (fibGap (2 * Δ) : ℝ) := by exact_mod_cast fibGap_pos (by omega)
  have hmu_ge : 1 / (2 * u) ≤ muExp (2 * Δ) := by
    rw [muExp_eq]
    exact one_div_le_one_div_of_le hgap_pos hgap_le
  have hexp_le_D : Real.exp (u / 2) ≤ (d : ℝ) ^ muExp (2 * Δ) := by
    rw [Real.rpow_def_of_pos hd_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (1 / (2 * u)) * u ^ 2 = u / 2 := by field_simp [show u ≠ 0 by linarith]
    have h2 : (1 / (2 * u)) * Real.log (d : ℝ) ≤ muExp (2 * Δ) * Real.log (d : ℝ) :=
      mul_le_mul_of_nonneg_right hmu_ge (by linarith)
    rw [← hu_sq] at h2
    rw [mul_comm, ← hu_sq]
    linarith
  -- Upper bound `32768 * Δ * log(d + 1) ≤ 65536 * u^4`
  have hΔ_le_u2 : (Δ : ℝ) ≤ u ^ 2 := by
    rw [Real.logb] at hΔ_rem
    have hloglog : Real.log (Real.log (d : ℝ)) ≤ u ^ 2 := by
      rw [hu_sq]
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log (d : ℝ))
      linarith
    have hdiv : Real.log (Real.log (d : ℝ)) / Real.log Real.goldenRatio ≤ 3 * u ^ 2 := by
      rw [div_le_iff₀ hlogφ_pos]
      have hnn : 0 ≤ u ^ 2 := by positivity
      nlinarith
    linarith
  have hd_ge_2 : (2 : ℝ) ≤ (d : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : Real.exp 1 ≤ Real.exp ((1000 : ℝ) ^ 2) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hlogd1_le : Real.log ((d + 1 : ℕ) : ℝ) ≤ 2 * u ^ 2 := by
    have h1 : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
    have h2 : Real.log ((d + 1 : ℕ) : ℝ) ≤ Real.log (2 * (d : ℝ)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) hd_pos.ne'] at h2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2); linarith
    linarith
  have hprod_le : 32768 * (Δ : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) ≤ 65536 * u ^ 4 := by
    have hΔ_nn : 0 ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
    have hlogd1_nn : 0 ≤ Real.log ((d + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by push_cast; linarith)
    nlinarith [mul_le_mul hΔ_le_u2 hlogd1_le hlogd1_nn (by positivity)]
  -- Compare `65536 * u^4` with `exp(u / 2)` via degree-10 Taylor term
  have htaylor : (u / 2) ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp (u / 2) :=
    Real.pow_div_factorial_le_exp (u / 2) (by linarith) 10
  have hu6 : (65536 : ℝ) * (1024 * (Nat.factorial 10 : ℝ)) ≤ u ^ 6 := by
    have hpow : (1000 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge 6
    have hnum : (65536 : ℝ) * (1024 * (Nat.factorial 10 : ℝ)) ≤ (1000 : ℝ) ^ 6 := by
      norm_num [Nat.factorial]
    exact hnum.trans hpow
  have h65_le_exp : 65536 * u ^ 4 ≤ Real.exp (u / 2) := by
    have hfac_pos : (0 : ℝ) < 1024 * (Nat.factorial 10 : ℝ) := by positivity
    have h1 : 65536 * u ^ 4 ≤ (u / 2) ^ 10 / (Nat.factorial 10 : ℝ) := by
      have hsimp : (u / 2) ^ 10 / (Nat.factorial 10 : ℝ) =
          u ^ 10 / (1024 * (Nat.factorial 10 : ℝ)) := by ring
      rw [hsimp, le_div_iff₀ hfac_pos]
      calc 65536 * u ^ 4 * (1024 * (Nat.factorial 10 : ℝ))
          = (65536 * (1024 * (Nat.factorial 10 : ℝ))) * u ^ 4 := by ring
        _ ≤ u ^ 6 * u ^ 4 := mul_le_mul_of_nonneg_right hu6 (by positivity)
        _ = u ^ 10 := by ring
    exact h1.trans htaylor
  have h1024 : (1024 : ℝ) ≤ 65536 * u ^ 4 := by
    have : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  exact ⟨h1024.trans (h65_le_exp.trans hexp_le_D), hprod_le.trans (h65_le_exp.trans hexp_le_D)⟩

/-- **Theorem 1 Remark regime**: When `4 * d ≤ Nat.log 2 n` (in particular `d = o(log N)`),
`d ≥ exp(1000²)`, and `Δ ≤ (1 / 4) * log_φ(log d)` with `N = d * n ^ 2`, every simple circuit `C`
of product-depth `≤ Δ` computing `IMM_{n, d}` satisfies the same `N^{Ω(d^{μ(2Δ)} / Δ)}` bound. -/
theorem theorem1_remark_regime {K : Type*} [Field K] {n d N Δ : ℕ} [NeZero n]
    (hΔ : 1 ≤ Δ) (hn : 2 ≤ n) (hN : N = d * n ^ 2) (hL : 4 * d ≤ Nat.log 2 n)
    (hd_large : Real.exp ((1000 : ℝ) ^ 2) ≤ (d : ℝ))
    (hΔ_rem : (Δ : ℝ) ≤ (1 / 4) * Real.logb Real.goldenRatio (Real.log (d : ℝ)))
    (e : Fin N → Fin d × Fin n × Fin n) {C : SPCircuit K N}
    (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ) (hCP : rename e C.polynomial = imm K n d) :
    (N : ℝ) ^ ((d : ℝ) ^ muExp (2 * Δ) / (32768 * (Δ : ℝ))) ≤ (C.size + N + 1 : ℝ) := by
  obtain ⟨hD, hdom⟩ := remark_exp_bound hΔ hd_large hΔ_rem
  have hd2 : 2 ≤ d := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : Real.exp 1 ≤ Real.exp ((1000 : ℝ) ^ 2) := Real.exp_le_exp.mpr (by norm_num)
    exact_mod_cast (h1.trans (h2.trans hd_large))
  have hd_le_logn : (d : ℝ) ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (4 * d) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos hL).trans (Nat.pow_log_le_self 2 (NeZero.ne n))
    have hlog : Real.log ((2 : ℝ) ^ (4 * d)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h2 := half_le_log_two
    push_cast at hlog
    nlinarith
  have hsm : (SPFormula.smCost d : ℝ) ^ Δ ≤ (n : ℝ) ^ ((d : ℝ) ^ muExp (2 * Δ) / 4096) := by
    have hsm_pos : (0 : ℝ) < (SPFormula.smCost d : ℝ) ^ Δ := by
      have := SPFormula.one_le_smCost d
      positivity
    rw [← Real.exp_log hsm_pos, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow]
    have hlog_sm := log_smCost_le hd2
    have hlogd1_nn : 0 ≤ Real.log ((d + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ d + 1 by omega))
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have h1 : (Δ : ℝ) * Real.log (SPFormula.smCost d : ℝ) ≤
        8 * (Δ : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) * (d : ℝ) := by
      nlinarith
    have h2 : 8 * (Δ : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) * (d : ℝ) ≤
        ((d : ℝ) ^ muExp (2 * Δ) / 4096) * Real.log (n : ℝ) := by
      have h3 : 8 * (Δ : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ muExp (2 * Δ) / 4096 := by
        linarith
      exact mul_le_mul h3 hd_le_logn (by positivity) (by positivity)
    linarith
  exact theorem1_general_circuit_lower_bound hΔ (by omega) hn hN hL hsm hD e hC hCΔ hCP

/-- **Unconditional non-vacuity of Theorem 1**: Concrete non-degenerate parameters
(`K = ℚ`, `Δ = 1`, `d = 2 ^ 20`, `n = 2 ^ (2 ^ 28)`) and a simple circuit computing `IMM_{n, d}`
satisfying every hypothesis of `theorem1_general_circuit_lower_bound` simultaneously. -/
theorem theorem1_nonvacuity :
    ∃ (Δ d n N : ℕ) (_ : NeZero n) (e : Fin N → Fin d × Fin n × Fin n) (C : SPCircuit ℚ N),
      1 ≤ Δ ∧ 1 ≤ d ∧ 2 ≤ n ∧ N = d * n ^ 2 ∧ 4 * d ≤ Nat.log 2 n ∧
      (SPFormula.smCost d : ℝ) ^ Δ ≤ (n : ℝ) ^ ((d : ℝ) ^ muExp (2 * Δ) / 4096) ∧
      1024 ≤ (d : ℝ) ^ muExp (2 * Δ) ∧
      C.IsSimple ∧ C.productDepth ≤ Δ ∧ rename e C.polynomial = imm ℚ n d := by
  have haux : ∀ d M K : ℕ, d = 2 ^ 20 → M = 2 ^ 28 → K = 2 ^ 26 →
      ∃ (Δ d' n' N : ℕ) (_ : NeZero n') (e : Fin N → Fin d' × Fin n' × Fin n')
        (C : SPCircuit ℚ N),
        1 ≤ Δ ∧ 1 ≤ d' ∧ 2 ≤ n' ∧ N = d' * n' ^ 2 ∧ 4 * d' ≤ Nat.log 2 n' ∧
        (SPFormula.smCost d' : ℝ) ^ Δ ≤ (n' : ℝ) ^ ((d' : ℝ) ^ muExp (2 * Δ) / 4096) ∧
        1024 ≤ (d' : ℝ) ^ muExp (2 * Δ) ∧
        C.IsSimple ∧ C.productDepth ≤ Δ ∧ rename e C.polynomial = imm ℚ n' d' := by
    intro d M K hd hM hK
    let n : ℕ := 2 ^ M
    have hne : NeZero n := ⟨pow_ne_zero M two_ne_zero⟩
    obtain ⟨C, hC, hCΔ, _, hCP⟩ := SPCircuit.exists_isSimple_imm ℚ n d
    have hN_eq : d * (n * n) = d * n ^ 2 := by rw [sq]
    have hD : (d : ℝ) ^ muExp (2 * 1) = 1024 := by
      rw [mul_one, muExp_eq, fibGap_two, Nat.cast_ofNat]
      have hd_eq : (d : ℝ) = (1024 : ℝ) ^ (2 : ℕ) := by rw [hd]; norm_num
      rw [hd_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    refine ⟨1, d, n, d * (n * n), hne, immVarEquiv n d, C,
      le_rfl, ?_, ?_, hN_eq, ?_, ?_, by rw [hD], hC, hCΔ, hCP⟩
    · rw [hd]; decide
    · exact (pow_one 2).symm.trans_le (Nat.pow_le_pow_right two_pos (by rw [hM]; decide))
    · rw [show Nat.log 2 n = M from Nat.log_pow one_lt_two M, hd, hM]; decide
    · rw [pow_one, hD]
      have hsm_nat : SPFormula.smCost d ≤ 2 ^ ((2 * 21 + 1) * (d + 1) + 2) :=
        SPFormula.smCost_le_two_pow (by rw [hd]; decide)
      have hsm_pow : SPFormula.smCost d ≤ 2 ^ K :=
        hsm_nat.trans (Nat.pow_le_pow_right two_pos (by rw [hd, hK]; decide))
      have hsm_real : (SPFormula.smCost d : ℝ) ≤ (2 : ℝ) ^ K := by
        have hcast : ((SPFormula.smCost d : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
          exact_mod_cast hsm_pow
        rwa [Nat.cast_pow, Nat.cast_ofNat] at hcast
      have hrhs : (n : ℝ) ^ ((1024 : ℝ) / 4096) = (2 : ℝ) ^ K := by
        have hn_cast : (n : ℝ) = (2 : ℝ) ^ (M : ℝ) := by
          dsimp only [n]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        rw [hn_cast, ← Real.rpow_mul zero_le_two]
        have hexp : (M : ℝ) * ((1024 : ℝ) / 4096) = (K : ℝ) := by rw [hM, hK]; norm_num
        rw [hexp, Real.rpow_natCast]
      rw [hrhs]
      exact hsm_real
  exact haux (2 ^ 20) (2 ^ 28) (2 ^ 26) rfl rfl rfl

end Theorem1

end Papers.lipics_mfcs_2022_18
