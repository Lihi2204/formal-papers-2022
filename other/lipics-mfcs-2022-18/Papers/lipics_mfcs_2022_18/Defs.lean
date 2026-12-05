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

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRankUpper
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearLowerBound
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearize
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Bhargav–Dutta–Saxena (MFCS 2022)

Core definitions, Fibonacci exponent sequences, depth-dependent Diophantine sequences
`(b_m, c_m, p, q)`, barrier matching polynomials `P_{(S, J_+, J_-, π, τ)}`, fractional-cost
approximation parameters `(fc, p_δ, n_δ, Δ')`, and direct recalls of Lemmas 5 and 6 from
`CslibFrontier.Computability.Circuit.Arithmetic`.

## Main definitions

- `Papers.«lipics-mfcs-2022-18».fibOffset`, `fibGap`, `muExp`: shifted Fibonacci numbers
  `F(0) = 1, F(1) = 2`, gap `G(i) = F(i) - 1`, and exponent `μ(Δ) = 1 / G(Δ)`.
- `Papers.«lipics-mfcs-2022-18».lbRadix`, `lbBaseB`, `lbCoeffAbs`, `lbCoeffC`, `lbParamP`,
  `lbParamQ`, `lbWord`: Section 4 depth-dependent base/coefficient sequences and unbiased word.
- `Papers.«lipics-mfcs-2022-18».WordBitIndex`, `posWeight`, `negWeight`, `ValidMatching`,
  `UnmatchedBits`, `matchedPoly`: Section 5 bit-matching polynomials `P_{(S, J_+, J_-, π, τ)}`.
- `Papers.«lipics-mfcs-2022-18».distToInt`, `fracCost`, `bestDenom`, `bestNum`, `stopDepth`:
  Section 5 Dirichlet fractional-cost tower.
- `Papers.«lipics-mfcs-2022-18».lemma5_wordPoly_of_imm`, `lemma6_setMultilinearize`:
  recalls of LST21 Lemma 8 and Proposition 9 / Forbes Corollary 27 via `CslibFrontier`.
-/

public section

namespace Papers.lipics_mfcs_2022_18

open MvPolynomial Cslib.Circuits.Arithmetic

/-! ### Shifted Fibonacci sequence and exponent `μ(Δ)` -/

section Fibonacci

/-- Shifted Fibonacci sequence starting at `F(0) = 1, F(1) = 2` (paper §1–2). -/
@[expose] def fibOffset (n : ℕ) : ℕ :=
  Nat.fib (n + 2)

/-- The denominator `G(i) := F(i) - 1` appearing in the lower and upper bounds (paper §3–4). -/
@[expose] def fibGap (n : ℕ) : ℕ :=
  fibOffset n - 1

/-- The lower-bound exponent `μ(Δ) := 1 / (F(Δ) - 1)` (paper §1). -/
@[expose] noncomputable def muExp (Δ : ℕ) : ℝ :=
  1 / (fibGap Δ : ℝ)

@[simp] theorem fibOffset_zero : fibOffset 0 = 1 := rfl
@[simp] theorem fibOffset_one : fibOffset 1 = 2 := rfl
@[simp] theorem fibOffset_two : fibOffset 2 = 3 := rfl
@[simp] theorem fibOffset_three : fibOffset 3 = 5 := rfl

theorem fibOffset_add_two (n : ℕ) :
    fibOffset (n + 2) = fibOffset n + fibOffset (n + 1) :=
  Nat.fib_add_two

theorem fibOffset_pos (n : ℕ) : 0 < fibOffset n := by
  cases n with
  | zero => decide
  | succ k => exact Nat.fib_pos.mpr (Nat.succ_pos _)

theorem one_le_fibOffset (n : ℕ) : 1 ≤ fibOffset n :=
  fibOffset_pos n

theorem fibOffset_mono : Monotone fibOffset :=
  fun _ _ h => Nat.fib_mono (Nat.add_le_add_right h 2)

theorem fibOffset_strictMono : StrictMono fibOffset := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero => decide
  | succ k =>
    rw [fibOffset_add_two]
    have := fibOffset_pos k
    omega

@[simp] theorem fibGap_zero : fibGap 0 = 0 := rfl
@[simp] theorem fibGap_one : fibGap 1 = 1 := rfl
@[simp] theorem fibGap_two : fibGap 2 = 2 := rfl
@[simp] theorem fibGap_three : fibGap 3 = 4 := rfl

theorem fibGap_add_two (n : ℕ) :
    fibGap (n + 2) = fibGap n + fibGap (n + 1) + 1 := by
  unfold fibGap
  have h1 := one_le_fibOffset n
  have h2 := one_le_fibOffset (n + 1)
  have h3 := fibOffset_add_two n
  omega

theorem fibGap_mono : Monotone fibGap :=
  fun _ _ h => Nat.sub_le_sub_right (fibOffset_mono h) 1

theorem fibGap_strictMono : StrictMono fibGap := by
  intro a b hab
  unfold fibGap
  have h1 := one_le_fibOffset a
  have h2 := fibOffset_strictMono hab
  omega

theorem fibGap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < fibGap n := by
  have h := fibGap_mono hn
  rw [fibGap_one] at h
  omega

theorem fibGap_sub_succ (n : ℕ) :
    fibGap (n + 2) - fibGap (n + 1) = fibOffset n := by
  unfold fibGap
  have h0 := one_le_fibOffset n
  have h1 := one_le_fibOffset (n + 1)
  have h2 := fibOffset_add_two n
  omega

theorem fibGap_sub_pos (n : ℕ) : 0 < fibGap (n + 1) - fibGap n := by
  have h := fibGap_strictMono (Nat.lt_succ_self n)
  rw [Nat.succ_eq_add_one] at h
  omega

theorem muExp_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < muExp Δ := by
  unfold muExp
  have : 0 < fibGap Δ := fibGap_pos hΔ
  positivity

end Fibonacci

/-! ### Section 4: Depth-dependent Diophantine sequences `(b_m, c_m, p, q)` -/

section LowerBoundSeq

/-- Radix `r_m := λ^{G(m+1) - G(m)} - 1` (paper §4). -/
@[expose] def lbRadix (lam m : ℕ) : ℕ :=
  lam ^ (fibGap (m + 1) - fibGap m) - 1

/-- Base sequence `b_0 = 1`, `b_1 = λ`, `b_m = b_{m-2} + r_{m-1} b_{m-1}` (paper §4). -/
@[expose] def lbBaseB (lam : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => lam
  | m + 2 => lbBaseB lam m + lbRadix lam (m + 1) * lbBaseB lam (m + 1)

/-- Magnitudes `|c_{Δ-2-t}|` built downward from `m = Δ - 2` (paper §4). -/
@[expose] def lbCoeffAbsRev (Δ lam : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2))
  | t + 2 => lbCoeffAbsRev Δ lam t +
      lbRadix lam (Δ - 2 - (t + 1)) * lbCoeffAbsRev Δ lam (t + 1)

/-- Magnitude `|c_m|` for `0 ≤ m ≤ Δ - 2` (paper §4). -/
@[expose] def lbCoeffAbs (Δ lam m : ℕ) : ℕ :=
  lbCoeffAbsRev Δ lam (Δ - 2 - m)

/-- Signed coefficient `c_m = (-1)^m |c_m|` for `0 ≤ m ≤ Δ - 2` (paper §4). -/
@[expose] def lbCoeffC (Δ lam m : ℕ) : ℤ :=
  ((-1 : ℤ) ^ m) * (lbCoeffAbs Δ lam m : ℤ)

/-- Numerator `p := c_0 = |c_0|` for `Δ ≥ 3` (paper §4). -/
@[expose] def lbParamP (Δ lam : ℕ) : ℕ :=
  lbCoeffAbs Δ lam 0

/-- Denominator `q := p b_1 - c_1 = c_0 λ + |c_1|` for `Δ ≥ 3` (paper §4). -/
@[expose] def lbParamQ (Δ lam : ℕ) : ℕ :=
  lbParamP Δ lam * lam + lbCoeffAbs Δ lam 1

/-- The `k`-unbiased greedy word over `{α k, -k}` where `α = 1 - p/q` and `q ∣ k` (paper §4). -/
@[expose] def lbWord (p q k d : ℕ) : Fin d → ℤ :=
  greedyWord ((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)) k d

@[simp] theorem lbBaseB_zero (lam : ℕ) : lbBaseB lam 0 = 1 := rfl
@[simp] theorem lbBaseB_one (lam : ℕ) : lbBaseB lam 1 = lam := rfl

theorem lbBaseB_add_two (lam m : ℕ) :
    lbBaseB lam (m + 2) = lbBaseB lam m + lbRadix lam (m + 1) * lbBaseB lam (m + 1) := rfl

theorem lbRadix_zero (lam : ℕ) : lbRadix lam 0 = lam - 1 := by
  simp [lbRadix]

theorem lbRadix_one (lam : ℕ) : lbRadix lam 1 = lam - 1 := by
  simp [lbRadix]

theorem lbCoeffAbs_top (Δ lam : ℕ) :
    lbCoeffAbs Δ lam (Δ - 2) = 1 := by
  simp [lbCoeffAbs, lbCoeffAbsRev]

theorem lbCoeffAbs_sub_three (Δ lam : ℕ) (hΔ : 3 ≤ Δ) :
    lbCoeffAbs Δ lam (Δ - 3) = lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2)) := by
  have h : Δ - 2 - (Δ - 3) = 1 := by omega
  simp [lbCoeffAbs, h, lbCoeffAbsRev]

theorem lbCoeffAbs_rec (Δ lam m : ℕ) (hm : m + 4 ≤ Δ) :
    lbCoeffAbs Δ lam m =
      lbCoeffAbs Δ lam (m + 2) + lbRadix lam (m + 1) * lbCoeffAbs Δ lam (m + 1) := by
  have h1 : Δ - 2 - m = (Δ - 2 - (m + 2)) + 2 := by omega
  have h2 : Δ - 2 - (m + 1) = (Δ - 2 - (m + 2)) + 1 := by omega
  have h3 : Δ - 2 - (Δ - 2 - (m + 1)) = m + 1 := by omega
  unfold lbCoeffAbs
  rw [h1, lbCoeffAbsRev, ← h2, h3]

theorem lbCoeffC_natAbs (Δ lam m : ℕ) :
    (lbCoeffC Δ lam m).natAbs = lbCoeffAbs Δ lam m := by
  simp [lbCoeffC, Int.natAbs_mul]

theorem lbCoeffC_zero (Δ lam : ℕ) :
    lbCoeffC Δ lam 0 = (lbParamP Δ lam : ℤ) := by
  simp [lbCoeffC, lbParamP]

theorem lbCoeffC_one (Δ lam : ℕ) :
    lbCoeffC Δ lam 1 = -(lbCoeffAbs Δ lam 1 : ℤ) := by
  simp [lbCoeffC]

theorem lbParamQ_cast (Δ lam : ℕ) :
    (lbParamQ Δ lam : ℤ) = (lbParamP Δ lam : ℤ) * (lbBaseB lam 1 : ℤ) - lbCoeffC Δ lam 1 := by
  rw [lbParamQ, lbBaseB_one, lbCoeffC_one]
  push_cast
  ring

end LowerBoundSeq

/-! ### Section 2 Recalls: Lemma 5 and Lemma 6 via `CslibFrontier` -/

section Recalls

/-- **Lemma 5** ([LST21, Lemma 8]): For any `b`-unbiased word `w` and `n ≥ 2^b`, any
syntactically set-multilinear formula of product-depth `Δ` computing `IMM_{n, d}` transforms into
a syntactically set-multilinear formula of the same size and product-depth computing the word
polynomial `P_w` (fixed sink `0`), whose relative rank is at least `2^{-b/2}`. -/
theorem lemma5_wordPoly_of_imm {K : Type*} [Field K] {n d N b Δ : ℕ} [NeZero n]
    {w : Fin d → ℤ} (hw : IsUnbiased w b) (hn : 2 ^ b ≤ n)
    (e : Fin N → Fin d × Fin n × Fin n) {F : SPFormula K N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    ∃ (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
      (G : SPFormula K (Fintype.card (WordVar w))),
      G.IsSetMultilinear (fun j => (f.symm j).1) Finset.univ ∧
      G.productDepth ≤ Δ ∧
      G.nodeCount = F.nodeCount ∧
      G.polynomial = rename f (wordPoly K w 0) ∧
      (2 : ℝ) ^ (-(b : ℝ) / 2) ≤ relRank Sigma.fst (wordPos w) (wordNeg w) (wordPoly K w 0) := by
  classical
  let f := Fintype.equivFin (WordVar w)
  let ρ : Fin N → Option (Fin (Fintype.card (WordVar w))) :=
    fun v => (wordSubst w 0 n K (e v)).elim (fun x => some (f x)) (fun _ => none)
  let G := SPFormula.subst ρ F
  have hρ : ∀ v j, ρ v = some j → (f.symm j).1 = (e v).1 := by
    intro v j hv
    simp only [ρ] at hv
    rcases h : wordSubst w 0 n K (e v) with x | a <;>
      simp only [h, Sum.elim_inl, Sum.elim_inr, Option.some.injEq, reduceCtorEq] at hv
    subst hv
    simpa only [Equiv.symm_apply_apply] using wordSubst_eq_inl h
  have hτ : 0 < 2 ^ (∑ i, w i).natAbs := Nat.two_pow_pos _
  have hGP : G.polynomial = rename f (wordPoly K w 0) := by
    rw [← projection_wordSubst_imm hw hn hτ, ← hFP, SPFormula.polynomial_subst]
    change _ = ((rename f).comp ((projection (wordSubst w 0 n K)).comp (rename e))) F.polynomial
    congr 1
    refine algHom_ext fun v => ?_
    simp only [aeval_X, AlgHom.comp_apply, rename_X, projection_X, ρ]
    rcases h : wordSubst w 0 n K (e v) with x | a
    · simp
    · simp [wordSubst_eq_inr h]
  have hsum : (∑ i, w i).natAbs ≤ b := by
    simpa using hw d le_rfl
  have hrk : (2 : ℝ) ^ (-(b : ℝ) / 2) ≤
      relRank Sigma.fst (wordPos w) (wordNeg w) (wordPoly K w 0) := by
    rw [relRank_wordPoly hτ]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((∑ i, w i).natAbs : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsum
    linarith
  exact ⟨f, G, hF.subst hρ, by simpa [G] using hFΔ, SPFormula.nodeCount_subst ρ F, hGP, hrk⟩

/-- **Lemma 6** ([LST21, Proposition 9] / [Forbes24, Corollary 27]): Any algebraic formula `F` of
product-depth `Δ` over any field `K` computing a set-multilinear polynomial `P` on `d` blocks can
be converted into a syntactically set-multilinear formula of product-depth at most `2 Δ` and size
at most `smCost d ^ Δ * F.nodeCount` computing `P`. -/
theorem lemma6_setMultilinearize {K : Type*} [Field K] {N d Δ : ℕ}
    (blk : Fin N → Fin d) {F : SPFormula K N}
    (hFΔ : F.productDepth ≤ Δ)
    (hP : MvPolynomial.IsSetMultilinear blk Finset.univ F.polynomial) :
    ∃ G : SPFormula K N,
      G.IsSetMultilinear blk Finset.univ ∧
      G.productDepth ≤ 2 * Δ ∧
      G.nodeCount ≤ SPFormula.smCost d ^ Δ * F.nodeCount ∧
      G.polynomial = F.polynomial := by
  classical
  refine ⟨SPFormula.smPart blk Finset.univ F,
    SPFormula.isSetMultilinear_smPart Finset.univ F,
    (SPFormula.productDepth_smPart_le Finset.univ F).trans (Nat.mul_le_mul_left 2 hFΔ),
    (SPFormula.nodeCount_smPart_le Finset.univ F).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (SPFormula.one_le_smCost d) hFΔ)),
    ?_⟩
  rw [SPFormula.polynomial_smPart, hP.smProj_eq_self]

end Recalls

/-! ### Section 5: Barrier Polynomials and Fractional-Cost Tower -/

section BarrierDefs

/-- Bit positions `I(S)` associated with a subset of blocks `S ⊆ Fin d` (paper §5). -/
abbrev WordBitIndex {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) : Type :=
  Σ i : {i : Fin d // i ∈ S}, Fin (w i.1).natAbs

/-- Positive total weight `k_+ = ∑_{i ∈ S_+} |w_i|` on a subset `S` (paper §5). -/
@[expose] def posWeight {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) : ℕ :=
  ∑ i ∈ wordPos w ∩ S, (w i).natAbs

/-- Negative total weight `k_- = ∑_{i ∈ S_-} |w_i|` on a subset `S` (paper §5). -/
@[expose] def negWeight {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) : ℕ :=
  ∑ i ∈ wordNeg w ∩ S, (w i).natAbs

theorem card_wordBitIndex {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    Fintype.card (WordBitIndex w S) = ∑ i ∈ S, (w i).natAbs := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach S (fun i => (w i).natAbs)

theorem posWeight_sub_negWeight {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    (posWeight w S : ℤ) - (negWeight w S : ℤ) = ∑ i ∈ S, w i := by
  classical
  unfold posWeight negWeight
  push_cast
  have hpos : ∑ i ∈ wordPos w ∩ S, |w i| = ∑ i ∈ wordPos w ∩ S, w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hwi : 0 ≤ w i := by simpa [wordPos] using (Finset.mem_inter.mp hi).1
    exact abs_of_nonneg hwi
  have hneg : ∑ i ∈ wordNeg w ∩ S, |w i| = ∑ i ∈ wordNeg w ∩ S, (-w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hwi : w i < 0 := by simpa [wordNeg] using (Finset.mem_inter.mp hi).1
    exact abs_of_neg hwi
  rw [hpos, hneg, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hdisj : Disjoint (wordPos w ∩ S) (wordNeg w ∩ S) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    have h1' : 0 ≤ w i := by simpa [wordPos] using (Finset.mem_inter.mp h1).1
    have h2' : w i < 0 := by simpa [wordNeg] using (Finset.mem_inter.mp h2).1
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_inter, mem_wordBlocks]
  constructor
  · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
  · intro hi
    by_cases h : 0 ≤ w i
    · exact Or.inl ⟨h, hi⟩
    · exact Or.inr ⟨by omega, hi⟩

/-- A valid bit-matching `(S, J_+, J_-, π)` between the positive and negative bit positions of `S`
with `|J_+| = |J_-| = min(k_+, k_-)` (paper §5). -/
structure ValidMatching {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) where
  /-- Matched positive bit positions `J_+ ⊆ I(S_+)`. -/
  JPos : Finset (WordBitIndex w (wordPos w ∩ S))
  /-- Matched negative bit positions `J_- ⊆ I(S_-)`. -/
  JNeg : Finset (WordBitIndex w (wordNeg w ∩ S))
  /-- Bijection `π : J_+ ≃ J_-`. -/
  bij : {x // x ∈ JPos} ≃ {y // y ∈ JNeg}
  /-- Cardinality condition `|J_+| = min(k_+, k_-)`. -/
  card_JPos : JPos.card = min (posWeight w S) (negWeight w S)

/-- Unmatched bit positions of a valid matching (empty on the lighter side, size `|w_S|` on the
heavier side). -/
abbrev UnmatchedBits {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) : Type :=
  {x : WordBitIndex w (wordPos w ∩ S) // x ∉ M.JPos} ⊕
    {y : WordBitIndex w (wordNeg w ∩ S) // y ∉ M.JNeg}

/-- Bit value of a block choice `c : BlockChoice Sigma.fst S` at bit position `p`. -/
@[expose] def choiceBit {d : ℕ} {w : Fin d → ℤ} {S T : Finset (Fin d)} (hTS : T ⊆ S)
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) (p : WordBitIndex w T) : Bool :=
  Nat.testBit (c ⟨p.1.1, hTS p.1.2⟩).1.2.val p.2.val

/-- Whether a set-multilinear monomial `c` on `S` satisfies the matching constraints `(M, τ)`. -/
@[expose] def MatchesAssignment {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) : Prop :=
  (∀ x : {x // x ∈ M.JPos},
    choiceBit Finset.inter_subset_right c x.1 =
      choiceBit Finset.inter_subset_right c (M.bij x).1) ∧
  (∀ x : {x // x ∉ M.JPos},
    choiceBit Finset.inter_subset_right c x.1 = τ (Sum.inl x)) ∧
  (∀ y : {y // y ∉ M.JNeg},
    choiceBit Finset.inter_subset_right c y.1 = τ (Sum.inr y))

/-- The barrier polynomial `P_{(S, J_+, J_-, π, τ)}` on `WordVar w` (paper §5). -/
noncomputable def matchedPoly (K : Type*) [CommSemiring K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) :
    MvPolynomial (WordVar w) K := by
  classical
  exact ∑ c : BlockChoice (Sigma.fst : WordVar w → Fin d) S,
    if MatchesAssignment M τ c then
      MvPolynomial.monomial (blockMonomial (Sigma.fst : WordVar w → Fin d) S c) 1
    else 0

theorem matchedPoly_eq_sum (K : Type*) [CommSemiring K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    [DecidablePred (MatchesAssignment M τ)] :
    matchedPoly K w S M τ =
      ∑ c : BlockChoice (Sigma.fst : WordVar w → Fin d) S,
        if MatchesAssignment M τ c then
          MvPolynomial.monomial (blockMonomial (Sigma.fst : WordVar w → Fin d) S c) 1
        else 0 := by
  unfold matchedPoly
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : MatchesAssignment M τ c <;> simp [h]

/-- Distance from a real number `x` to the nearest integer `|x - ⌊x⌉|` (paper §2, §5). -/
@[expose] noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- Fractional cost ratio `|q α - ⌊q α⌉| / q` for a positive integer `q` (paper §5). -/
@[expose] noncomputable def fracRatio (α : ℝ) (q : ℕ) : ℝ :=
  distToInt ((q : ℝ) * α) / (q : ℝ)

/-- One step of the fractional-cost recursion: given previous cost `prevFc` and radius `R`,
returns `(fc(δ), p_δ)` minimizing `fracRatio α q` over `1 ≤ q < R / prevFc` (paper §5). -/
noncomputable def fracCostStep (α R prevFc : ℝ) : ℝ × ℕ := by
  classical
  by_cases h : prevFc ≤ 0 ∨ R / prevFc ≤ 1
  · exact (0, 1)
  · have hlt : 1 < ⌈R / prevFc⌉₊ := by
      have hgt : 1 < R / prevFc := not_le.mp (not_or.mp h).2
      exact Nat.one_lt_cast.mp (hgt.trans_le (Nat.le_ceil _))
    let I : Finset ℕ := Finset.Ico 1 ⌈R / prevFc⌉₊
    have hI : I.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
    let val : ℝ := (I.image (fracRatio α)).min' (hI.image _)
    have hmin : (I.filter fun q => fracRatio α q = val).Nonempty := by
      obtain ⟨q, hqI, hqv⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (I.image (fracRatio α)) (hI.image _))
      exact ⟨q, Finset.mem_filter.mpr ⟨hqI, hqv⟩⟩
    exact (val, (I.filter fun q => fracRatio α q = val).min' hmin)

theorem fracCostStep_of_le {α R prevFc : ℝ} (h : prevFc ≤ 0 ∨ R / prevFc ≤ 1) :
    fracCostStep α R prevFc = (0, 1) := by
  unfold fracCostStep
  simp [h]

theorem fracCostStep_spec {α R prevFc : ℝ} (hp : 0 < prevFc) (hR : 1 < R / prevFc) :
    let res := fracCostStep α R prevFc
    1 ≤ res.2 ∧ (res.2 : ℝ) < R / prevFc ∧ fracRatio α res.2 = res.1 ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) < R / prevFc → res.1 ≤ fracRatio α q) ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) < R / prevFc → fracRatio α q = res.1 → res.2 ≤ q) := by
  classical
  have hnot : ¬ (prevFc ≤ 0 ∨ R / prevFc ≤ 1) := by
    push Not
    exact ⟨hp, hR⟩
  have hlt : 1 < ⌈R / prevFc⌉₊ :=
    Nat.one_lt_cast.mp (hR.trans_le (Nat.le_ceil _))
  let I : Finset ℕ := Finset.Ico 1 ⌈R / prevFc⌉₊
  have hI : I.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
  let val : ℝ := (I.image (fracRatio α)).min' (hI.image _)
  have hmin : (I.filter fun q => fracRatio α q = val).Nonempty := by
    obtain ⟨q, hqI, hqv⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (I.image (fracRatio α)) (hI.image _))
    exact ⟨q, Finset.mem_filter.mpr ⟨hqI, hqv⟩⟩
  have hstep : fracCostStep α R prevFc = (val, (I.filter fun q => fracRatio α q =
    val).min' hmin) := by
    unfold fracCostStep
    simp [hnot, I, val]
  dsimp only
  rw [hstep]
  have hmem := Finset.min'_mem (I.filter fun q => fracRatio α q = val) hmin
  rw [Finset.mem_filter, Finset.mem_Ico] at hmem
  have hmem_lt : (((I.filter fun q => fracRatio α q = val).min' hmin : ℕ) : ℝ) < R / prevFc :=
    Nat.lt_ceil.mp hmem.1.2
  refine ⟨hmem.1.1, hmem_lt, hmem.2, ?_, ?_⟩
  · intro q hq1 hq2
    have hqI : q ∈ I := Finset.mem_Ico.mpr ⟨hq1, Nat.lt_ceil.mpr hq2⟩
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqI)
  · intro q hq1 hq2 hqv
    have hqI : q ∈ I := Finset.mem_Ico.mpr ⟨hq1, Nat.lt_ceil.mpr hq2⟩
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hqI, hqv⟩)

/-- Pair `(fc(δ), p_δ)` defined recursively from `fc(0) = 1`, `p_0 = 1` (paper §5). -/
noncomputable def fracCostPair (α R : ℝ) : ℕ → ℝ × ℕ
  | 0 => (1, 1)
  | δ + 1 => fracCostStep α R (fracCostPair α R δ).1

/-- The fractional cost `fc(δ)` (paper §5). -/
@[expose] noncomputable def fracCost (α R : ℝ) (δ : ℕ) : ℝ :=
  (fracCostPair α R δ).1

/-- The least minimizer `p_δ` attaining `fc(δ)` (paper §5). -/
@[expose] noncomputable def bestDenom (α R : ℝ) (δ : ℕ) : ℕ :=
  (fracCostPair α R δ).2

/-- The nearest integer `n_δ := ⌊p_δ α⌉` (paper §5). -/
@[expose] noncomputable def bestNum (α R : ℝ) (δ : ℕ) : ℕ :=
  (round ((bestDenom α R δ : ℝ) * α)).toNat

/-- The stopping depth `Δ' ≤ Δ - 1`: smallest `δ ≤ Δ - 1` with `fc(δ) ≤ 2 R / p_Δ` (paper §5). -/
noncomputable def stopDepth (α R : ℝ) (Δ pΔ : ℕ) : ℕ := by
  classical
  let S := (Finset.range Δ).filter (fun δ => fracCost α R δ * (pΔ : ℝ) ≤ 2 * R)
  exact if h : S.Nonempty then S.min' h else Δ - 1

/-- Effective `(p_δ, n_δ)` incorporating the redefinition `p_{Δ'+1} := p_Δ`, `n_{Δ'+1} := n_Δ`
of property (C2) (paper §5). -/
@[expose] noncomputable def effDenom (α R : ℝ) (Δ pΔ : ℕ) (δ : ℕ) : ℕ :=
  if δ = stopDepth α R Δ pΔ + 1 then pΔ else bestDenom α R δ

/-- Effective `n_δ` incorporating `n_{Δ'+1} := n_Δ` (paper §5). -/
@[expose] noncomputable def effNum (α R : ℝ) (Δ pΔ nΔ : ℕ) (δ : ℕ) : ℕ :=
  if δ = stopDepth α R Δ pΔ + 1 then nΔ else bestNum α R δ

@[simp] theorem fracCost_zero (α R : ℝ) : fracCost α R 0 = 1 := by
  simp [fracCost, fracCostPair]

@[simp] theorem bestDenom_zero (α R : ℝ) : bestDenom α R 0 = 1 := by
  simp [bestDenom, fracCostPair]

theorem fracCost_succ (α R : ℝ) (δ : ℕ) :
    fracCost α R (δ + 1) = (fracCostStep α R (fracCost α R δ)).1 := by
  simp [fracCost, fracCostPair]

theorem bestDenom_succ (α R : ℝ) (δ : ℕ) :
    bestDenom α R (δ + 1) = (fracCostStep α R (fracCost α R δ)).2 := by
  simp [bestDenom, fracCost, fracCostPair]

theorem stopDepth_spec {α R : ℝ} {Δ pΔ : ℕ}
    (hex : ∃ δ < Δ, fracCost α R δ * (pΔ : ℝ) ≤ 2 * R) :
    stopDepth α R Δ pΔ < Δ ∧
      fracCost α R (stopDepth α R Δ pΔ) * (pΔ : ℝ) ≤ 2 * R ∧
      ∀ δ < stopDepth α R Δ pΔ, 2 * R < fracCost α R δ * (pΔ : ℝ) := by
  classical
  let S := (Finset.range Δ).filter (fun δ => fracCost α R δ * (pΔ : ℝ) ≤ 2 * R)
  obtain ⟨δ₀, hδ₀, hle⟩ := hex
  have hS : S.Nonempty := ⟨δ₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hδ₀, hle⟩⟩
  have hdef : stopDepth α R Δ pΔ = S.min' hS := by
    unfold stopDepth
    simp [S, hS]
  rw [hdef]
  have hmem := Finset.min'_mem S hS
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨hmem.1, hmem.2, fun δ hδ => ?_⟩
  by_contra hnot
  push Not at hnot
  have hδS : δ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hδ.trans hmem.1), hnot⟩
  exact absurd (Finset.min'_le S δ hδS) (not_le.mpr hδ)

end BarrierDefs

end Papers.lipics_mfcs_2022_18
