module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2205_02168.AppendixBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Coefficient Size Bounds in Algebraic Proofs (Appendix A, Theorems A.1–A.2)

Formalizes Theorems A.1 and A.2 (`main.tex:1844-1886`):
- `theorem_sa_coeff_ub` (Theorem A.1, `main.tex:1850-1862`): every degree-`d` real Sherali–Adams
  refutation of `φ` on `n` variables converts to a degree-`d` integral Sherali–Adams refutation
  (`UnarySARefutation φ`) with every coefficient bounded by `exp(n^{O(d)})`.
- `theorem_ns_coeff_ub` (Theorem A.2, `main.tex:1868-1886`): every degree-`d` `ℤ`-Nullstellensatz
  refutation (`UnaryNSRefutation φ`) on `n` variables converts to a degree-`d` `ℤ`-Nullstellensatz
  refutation with every coefficient bounded by `exp(n^{O(d)})`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString
open scoped Nat Matrix

public section

/-! ## Theorem A.1: Small-coefficient integral Sherali–Adams (`main.tex:1850-1862`) -/

/-- **Theorem A.1 (`main.tex:1850-1862`)**: If a CNF formula `φ` on `n = Fintype.card V` variables
admits a degree-`d` real Sherali–Adams refutation, then it admits a degree-`d` integral
Sherali–Adams refutation (`UnarySARefutation φ`) in which every multiplier coefficient and every
conical-junta weight is bounded in magnitude by
`(3 * (2 * n + 1) ^ (2 * d))! * ((n + 1) ^ d + 1) ^ (3 * (2 * n + 1) ^ (2 * d)) = exp(n^{O(d)})`. -/
public theorem theorem_sa_coeff_ub {V : Type*} [Fintype V] [DecidableEq V]
    {φ : CNF V} {d : ℕ} (π : SARefutation φ) (hd : π.HasDegree d) :
    let n := Fintype.card V
    let K := 3 * (2 * n + 1) ^ (2 * d)
    let M := (n + 1) ^ d
    let B := K ! * (M + 1) ^ K
    ∃ π' : UnarySARefutation φ,
      π'.degree ≤ d ∧
      (∀ (i : Fin φ.length) (S : Finset V), |(π'.poly i) S| ≤ (B : ℤ)) ∧
      (∀ p ∈ π'.junta.terms, p.1 ≤ B) ∧
      π'.size ≤ 1 + (K + 1) * M ^ 2 * B := by
  classical
  intro n K M B
  -- Index types for monomials `Mon`, canonical conjunctions `JIdx`, and active clauses `ActIdx`.
  let Mon := { S : Finset V // S.card ≤ d }
  let JIdx := { p : Finset V × Finset V // Disjoint p.1 p.2 ∧ p.1.card + p.2.card ≤ d }
  let hasClause (k : JIdx) : Prop :=
    ∃ i : Fin φ.length, (φ.get i).length ≤ d ∧
      clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2
  -- For each active `k : JIdx`, choose a representative clause of MINIMUM length in `φ`.
  let minLenClause (k : JIdx) (hk : hasClause k) : Fin φ.length :=
    let s := Finset.univ.filter fun i : Fin φ.length =>
      (φ.get i).length ≤ d ∧ clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2
    have hs : s.Nonempty := by
      rcases hk with ⟨i, h1, h2⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩
    Classical.choose (Finset.exists_min_image s (fun i => (φ.get i).length) hs)
  have hminLen_spec : ∀ (k : JIdx) (hk : hasClause k),
      (φ.get (minLenClause k hk)).length ≤ d ∧
      clauseNegML (R := ℤ) (φ.get (minLenClause k hk)) = conjML (R := ℤ) k.1.1 k.1.2 ∧
      ∀ i : Fin φ.length, (φ.get i).length ≤ d →
        clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2 →
        (φ.get (minLenClause k hk)).length ≤ (φ.get i).length := by
    intro k hk
    let s := Finset.univ.filter fun i : Fin φ.length =>
      (φ.get i).length ≤ d ∧ clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2
    have hs : s.Nonempty := by
      rcases hk with ⟨i, h1, h2⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩
    have hsp := Classical.choose_spec (Finset.exists_min_image s (fun i => (φ.get i).length) hs)
    have hmem := Finset.mem_filter.mp hsp.1
    exact ⟨hmem.2.1, hmem.2.2, fun i hi1 hi2 =>
      hsp.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1, hi2⟩)⟩
  let ActPair := { p : JIdx × Mon //
    ∃ hk : hasClause p.1, p.2.1.card + (φ.get (minLenClause p.1 hk)).length ≤ d }
  let Col := (Bool × ActPair) ⊕ JIdx
  -- Linear system `A *ᵥ x = b`, `x ≥ 0` over `Mon` rows and `Col` columns.
  let colPoly (c : Col) : MLPoly V ℤ :=
    match c with
    | Sum.inl (false, ⟨(k, S), _⟩) => mulML (Finsupp.single S.1 1) (conjML (R := ℤ) k.1.1 k.1.2)
    | Sum.inl (true, ⟨(k, S), _⟩) => -(mulML (Finsupp.single S.1 1) (conjML (R := ℤ) k.1.1 k.1.2))
    | Sum.inr k => -(conjML (R := ℤ) k.1.1 k.1.2)
  let A : Matrix Mon Col ℤ := Matrix.of fun S c => colPoly c S.1
  let b : Mon → ℤ := fun S => if S.1 = ∅ then 1 else 0
  have hA_bound : ∀ (S : Mon) (c : Col), |A S c| ≤ (1 : ℕ) := by
    intro S c
    rcases c with ⟨bSign, ⟨⟨k, U⟩, _⟩⟩ | k
    · cases bSign
      · simpa [A, colPoly] using mulML_single_conjML_coeff_abs_le_one U.1 k.1.1 k.1.2 k.2.1 S.1
      · simpa [A, colPoly] using mulML_single_conjML_coeff_abs_le_one U.1 k.1.1 k.1.2 k.2.1 S.1
    · simpa [A, colPoly] using conjML_coeff_abs_le_one k.2.1 S.1
  have hb_bound : ∀ S : Mon, |b S| ≤ (1 : ℕ) := by
    intro S; dsimp only [b]; split_ifs <;> simp
  -- Convert the real SA refutation `π` into a nonnegative real solution `x : Col → ℝ`.
  -- For each clause `i` with `π.poly i ≠ 0`, `clauseNegML (φ.get i)` is either `0` or `conjML k`.
  let qR (i : Fin φ.length) : MLPoly V ℝ := multilinearReduce (π.poly i)
  have hqR_deg : ∀ i : Fin φ.length, qR i ≠ 0 → degML (qR i) + (φ.get i).length ≤ d := by
    intro i hne
    have hpi : π.poly i ≠ 0 := by
      intro h0; apply hne; simp [qR, h0, multilinearReduce_eq_sum]
    have h1 := degML_multilinearReduce_le (π.poly i)
    have h2 := hd.1 i hpi
    dsimp only [qR]
    omega
  -- Map each non-zero-negation active clause `i` to its unique `k : JIdx`.
  have hclause_k : ∀ i : Fin φ.length, (φ.get i).length ≤ d →
      clauseNegML (R := ℤ) (φ.get i) = 0 ∨
      ∃ k : JIdx, clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2 := by
    intro i hlen
    rcases termML_eq_zero_or_conjML (R := ℤ) ((φ.get i).map Std.Sat.Literal.negate) with
      h0 | ⟨P, N, hdisj, hcard, hEq⟩
    · exact Or.inl h0
    · refine Or.inr ⟨⟨(P, N), hdisj, ?_⟩, hEq⟩
      exact le_trans (by simpa using hcard) hlen
  -- Aggregate real multiplier coefficients on each `(k, S) : ActPair`.
  let coeffAgg (p : ActPair) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin φ.length =>
        (φ.get i).length ≤ d ∧
        clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2),
      qR i p.1.2.1
  -- Aggregate real junta weights on each `k : JIdx`.
  let juntaAgg (k : JIdx) : ℝ :=
    (π.junta.terms.filter (fun t =>
      termML (R := ℤ) t.2 = conjML (R := ℤ) k.1.1 k.1.2) |>.map Prod.fst).sum
  let x : Col → ℝ
    | Sum.inl (false, p) => max (coeffAgg p) 0
    | Sum.inl (true, p) => max (-(coeffAgg p)) 0
    | Sum.inr k => juntaAgg k
  have hx_nonneg : 0 ≤ x := by
    intro c
    rcases c with ⟨bSign, p⟩ | k
    · cases bSign <;> simp [x]
    · simp only [x, juntaAgg]
      refine List.sum_nonneg ?_
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨t, ht, rfl⟩
      exact π.junta.nonneg t (List.mem_filter.mp ht).1
  -- Check that `conjML` is injective on `JIdx`!
  have hconj_inj : ∀ k₁ k₂ : JIdx,
      conjML (R := ℤ) k₁.1.1 k₁.1.2 = conjML (R := ℤ) k₂.1.1 k₂.1.2 → k₁ = k₂ := by
    intro k₁ k₂ hEq
    -- Compare evaluations on `x_v = decide (v ∈ k₁.1.1)` and single-bit flips!
    have hev : ∀ z : V → Bool,
        ((∀ v ∈ k₁.1.1, z v = true) ∧ (∀ v ∈ k₁.1.2, z v = false)) ↔
        ((∀ v ∈ k₂.1.1, z v = true) ∧ (∀ v ∈ k₂.1.2, z v = false)) := by
      intro z
      have h := congrArg (fun p => evalML p z) hEq
      rw [evalML_conjML k₁.2.1, evalML_conjML k₂.2.1] at h
      by_cases h1 : (∀ v ∈ k₁.1.1, z v = true) ∧ (∀ v ∈ k₁.1.2, z v = false) <;>
        by_cases h2 : (∀ v ∈ k₂.1.1, z v = true) ∧ (∀ v ∈ k₂.1.2, z v = false)
      · exact iff_of_true h1 h2
      · rw [ite_eq_left h1, ite_eq_right h2] at h; exact absurd h one_ne_zero
      · rw [ite_eq_right h1, ite_eq_left h2] at h; exact absurd h zero_ne_one
      · exact iff_of_false h1 h2
    apply Subtype.ext; apply Prod.ext
    · ext v
      constructor
      · intro hv
        by_contra hnot
        let z : V → Bool := fun w => if w = v then false else decide (w ∈ k₂.1.1)
        have hz2 : (∀ w ∈ k₂.1.1, z w = true) ∧ (∀ w ∈ k₂.1.2, z w = false) := by
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · have hne : w ≠ v := fun h => hnot (h ▸ hw)
            simp [z, hne, hw]
          · dsimp only [z]
            split_ifs
            · rfl
            · have hnw : w ∉ k₂.1.1 := fun h => Finset.disjoint_left.mp k₂.2.1 h hw
              simp [hnw]
        have hz1 := (hev z).mpr hz2
        have := hz1.1 v hv
        simp [z] at this
      · intro hv
        by_contra hnot
        let z : V → Bool := fun w => if w = v then false else decide (w ∈ k₁.1.1)
        have hz1 : (∀ w ∈ k₁.1.1, z w = true) ∧ (∀ w ∈ k₁.1.2, z w = false) := by
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · have hne : w ≠ v := fun h => hnot (h ▸ hw)
            simp [z, hne, hw]
          · dsimp only [z]
            split_ifs
            · rfl
            · have hnw : w ∉ k₁.1.1 := fun h => Finset.disjoint_left.mp k₁.2.1 h hw
              simp [hnw]
        have hz2 := (hev z).mp hz1
        have := hz2.1 v hv
        simp [z] at this
    · ext v
      constructor
      · intro hv
        by_contra hnot
        let z : V → Bool := fun w => if w = v then true else decide (w ∈ k₂.1.1)
        have hz2 : (∀ w ∈ k₂.1.1, z w = true) ∧ (∀ w ∈ k₂.1.2, z w = false) := by
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · dsimp only [z]; split_ifs <;> simp [hw]
          · have hne : w ≠ v := fun h => hnot (h ▸ hw)
            have hnw : w ∉ k₂.1.1 := fun h => Finset.disjoint_left.mp k₂.2.1 h hw
            simp [z, hne, hnw]
        have hz1 := (hev z).mpr hz2
        have := hz1.2 v hv
        simp [z] at this
      · intro hv
        by_contra hnot
        let z : V → Bool := fun w => if w = v then true else decide (w ∈ k₁.1.1)
        have hz1 : (∀ w ∈ k₁.1.1, z w = true) ∧ (∀ w ∈ k₁.1.2, z w = false) := by
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · dsimp only [z]; split_ifs <;> simp [hw]
          · have hne : w ≠ v := fun h => hnot (h ▸ hw)
            have hnw : w ∉ k₁.1.1 := fun h => Finset.disjoint_left.mp k₁.2.1 h hw
            simp [z, hne, hnw]
        have hz2 := (hev z).mp hz1
        have := hz2.2 v hv
        simp [z] at this
  -- Prove the multilinear polynomial identity for `x`!
  have hpoly_eq :
      (∑ c : Col, x c • mapMLIntToReal (colPoly c)) = Finsupp.single ∅ (1 : ℝ) := by
    apply eq_of_evalML_eq; intro z
    rw [evalML_sum, evalML_single]
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, one_mul]
    have hsmul_ev : ∀ (r : ℝ) (p : MLPoly V ℝ), evalML (r • p) z = r * evalML p z := by
      intro r p; simp only [evalML_eq_sum]
      rw [Finsupp.sum_smul_index' (by intro _; simp)]
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    have hev_cast : ∀ (p : MLPoly V ℤ),
        evalML (mapMLIntToReal p) z = (evalML (R := ℤ) p z : ℝ) := by
      intro p; simp only [mapMLIntToReal_eq_mapRange, evalML_eq_sum]
      rw [Finsupp.sum_mapRange_index (by intro _; simp)]
      simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, x, colPoly]
    -- Combine `pos - neg` for each `p : ActPair`.
    have hlhs :
        (∑ p : ActPair,
          evalML (max (-coeffAgg p) 0 •
            mapMLIntToReal (-mulML (Finsupp.single p.1.2.1 1)
              (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2))) z) +
        (∑ p : ActPair,
          evalML (max (coeffAgg p) 0 •
            mapMLIntToReal (mulML (Finsupp.single p.1.2.1 1)
              (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2))) z) =
        ∑ i : Fin φ.length, MvPolynomial.eval (bitPoint z) (π.poly i * (φ.get i).toBoolPoly ℝ) := by
      have hterm_p : ∀ p : ActPair,
          evalML (max (-coeffAgg p) 0 •
            mapMLIntToReal (-mulML (Finsupp.single p.1.2.1 1)
              (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2))) z +
          evalML (max (coeffAgg p) 0 •
            mapMLIntToReal (mulML (Finsupp.single p.1.2.1 1)
              (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2))) z =
          coeffAgg p * (evalML (Finsupp.single p.1.2.1 (1 : ℝ)) z *
            evalML (conjML (R := ℝ) p.1.1.1.1 p.1.1.1.2) z) := by
        intro p
        rw [hsmul_ev, hsmul_ev, hev_cast, hev_cast]
        have hneg : evalML (-mulML (Finsupp.single p.1.2.1 (1 : ℤ))
              (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2)) z =
            -evalML (mulML (Finsupp.single p.1.2.1 (1 : ℤ))
              (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2)) z := by
          have := evalML_sub (0 : MLPoly V ℤ) (mulML (Finsupp.single p.1.2.1 1)
            (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2)) z
          simpa [evalML_zero] using this
        rw [hneg, Int.cast_neg]
        have hmul_eq : (evalML (R := ℤ) (mulML (Finsupp.single p.1.2.1 (1 : ℤ))
              (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2)) z : ℝ) =
            evalML (Finsupp.single p.1.2.1 (1 : ℝ)) z *
              evalML (conjML (R := ℝ) p.1.1.1.1 p.1.1.1.2) z := by
          rw [← hev_cast, mapMLIntToReal_mulML_single, mapMLIntToReal_conjML, evalML_mulML]
        rw [hmul_eq]
        have hsplit : max (coeffAgg p) 0 - max (-coeffAgg p) 0 = coeffAgg p := by
          rcases le_total 0 (coeffAgg p) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        conv_rhs => rw [← hsplit]
        ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hterm_p]
      -- Expand `coeffAgg p` and swap sums to match `∑ i, eval (π.poly i * C_i)`.
      have hswap : (∑ p : ActPair, coeffAgg p *
            (evalML (Finsupp.single p.1.2.1 (1 : ℝ)) z *
              evalML (conjML (R := ℝ) p.1.1.1.1 p.1.1.1.2) z)) =
          ∑ i : Fin φ.length, evalML (qR i) z * evalML (clauseNegML (R := ℝ) (φ.get i)) z := by
        -- Expand each term on LHS as a sum over `i`, then collect by `i`.
        have hlhs_expand :
            (∑ p : ActPair, coeffAgg p *
              (evalML (Finsupp.single p.1.2.1 (1 : ℝ)) z *
                evalML (conjML (R := ℝ) p.1.1.1.1 p.1.1.1.2) z)) =
            ∑ i : Fin φ.length, ∑ p : ActPair,
              if (φ.get i).length ≤ d ∧
                  clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2 then
                qR i p.1.2.1 * (evalML (Finsupp.single p.1.2.1 (1 : ℝ)) z *
                  evalML (conjML (R := ℝ) p.1.1.1.1 p.1.1.1.2) z)
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [coeffAgg]
          rw [Finset.sum_mul, Finset.sum_filter]
        rw [hlhs_expand]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hq0 : qR i = 0
        · simp [hq0, evalML_zero]
        · have hdeg_i := hqR_deg i hq0
          have hlen_i : (φ.get i).length ≤ d := by omega
          rcases hclause_k i hlen_i with hcz | ⟨k₀, hk₀⟩
          · have hczR : clauseNegML (R := ℝ) (φ.get i) = 0 := by
              rw [← mapMLIntToReal_clauseNegML, hcz]; simp [mapMLIntToReal_eq_mapRange]
            rw [hczR, evalML_zero, mul_zero]
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with hc
            · rw [hcz] at hc
              have h0 : evalML (conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2) z = 0 := by
                rw [← hc.2, evalML_zero]
              have h0R : evalML (conjML (R := ℝ) p.1.1.1.1 p.1.1.1.2) z = 0 := by
                rw [← mapMLIntToReal_conjML, hev_cast, h0, Int.cast_zero]
              simp [h0R]
            · rfl
          · have hk₀R : clauseNegML (R := ℝ) (φ.get i) = conjML (R := ℝ) k₀.1.1 k₀.1.2 := by
              rw [← mapMLIntToReal_clauseNegML, hk₀, mapMLIntToReal_conjML]
            rw [hk₀R]
            have hhas : hasClause k₀ := ⟨i, hlen_i, hk₀⟩
            have hmin_le : (φ.get (minLenClause k₀ hhas)).length ≤ (φ.get i).length :=
              (hminLen_spec k₀ hhas).2.2 i hlen_i hk₀
            -- Every `S ∈ (qR i).support` gives a unique `p : ActPair` with `p.1.1 = k₀`.
            let f : Mon → ℝ := fun S =>
              qR i S.1 * (evalML (Finsupp.single S.1 (1 : ℝ)) z *
                evalML (conjML (R := ℝ) k₀.1.1 k₀.1.2) z)
            have hqR_ev : evalML (qR i) z * evalML (conjML (R := ℝ) k₀.1.1 k₀.1.2) z =
                ∑ S : Mon, f S := by
              simp only [evalML_eq_sum]
              rw [Finsupp.sum, Finset.sum_mul]
              have hsub : (qR i).support ⊆ Finset.univ.image (Subtype.val : Mon → Finset V) := by
                intro S hS
                have hSc : S.card ≤ d := by have := degML_le_iff.mp le_rfl S hS; omega
                exact Finset.mem_image.mpr ⟨⟨S, hSc⟩, Finset.mem_univ _, rfl⟩
              rw [Finset.sum_subset hsub]
              · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
                refine Finset.sum_congr rfl fun S _ => by
                  dsimp only [f]; rw [evalML_single, one_mul, mul_assoc]; rfl
              · intro S _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
            let sMon : Finset Mon := Finset.univ.filter fun S : Mon =>
              S.1.card + (φ.get (minLenClause k₀ hhas)).length ≤ d
            let sAct : Finset ActPair := Finset.univ.filter fun p : ActPair => p.1.1 = k₀
            have hmon_eq : (∑ S : Mon, f S) = ∑ S ∈ sMon, f S := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
              have hgt : d < S.1.card + (φ.get (minLenClause k₀ hhas)).length := by
                simp only [sMon, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                exact hnot
              have h0 : qR i S.1 = 0 := by
                by_contra hne
                have hcard := degML_le_iff.mp le_rfl S.1 (Finsupp.mem_support_iff.mpr hne)
                omega
              simp [f, h0]
            have himg : sAct.image (fun p : ActPair => p.1.2) = sMon := by
              ext S; simp only [Finset.mem_image, sAct, sMon, Finset.mem_filter, Finset.mem_univ,
                true_and]
              constructor
              · rintro ⟨p, hp, rfl⟩
                rcases p.2 with ⟨hk, hle⟩
                simpa [hp] using hle
              · intro hS
                exact ⟨⟨(k₀, S), ⟨hhas, hS⟩⟩, rfl, rfl⟩
            have hinj : Set.InjOn (fun p : ActPair => p.1.2) (sAct : Set ActPair) := by
              intro p₁ hp₁ p₂ hp₂ hEq
              have h1 : p₁.1.1 = k₀ := (Finset.mem_filter.mp hp₁).2
              have h2 : p₂.1.1 = k₀ := (Finset.mem_filter.mp hp₂).2
              exact Subtype.ext (Prod.ext (h1.trans h2.symm) hEq)
            rw [hqR_ev, hmon_eq, ← himg, Finset.sum_image hinj, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpk : p.1.1 = k₀
            · rw [hpk]
              have hcond : (φ.get i).length ≤ d ∧
                  clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k₀.1.1 k₀.1.2 :=
                ⟨hlen_i, hk₀⟩
              rw [ite_eq_left hcond, ite_eq_left rfl]
            · have hnc : ¬ ((φ.get i).length ≤ d ∧
                  clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) p.1.1.1.1 p.1.1.1.2) := by
                rintro ⟨_, hEq⟩; rw [hk₀] at hEq; exact hpk (hconj_inj _ _ hEq).symm
              rw [ite_eq_right hnc, ite_eq_right hpk]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, evalML_multilinearReduce, eval_toBoolPoly_eq_evalML_clauseNegML]
    -- Compute the `Sum.inr k` junta sum `-π.junta.eval z`.
    have hrhs :
        (∑ k : JIdx,
          evalML (juntaAgg k • mapMLIntToReal (-conjML (R := ℤ) k.1.1 k.1.2)) z) =
        -π.junta.eval z := by
      have hterm_k : ∀ k : JIdx,
          evalML (juntaAgg k • mapMLIntToReal (-conjML (R := ℤ) k.1.1 k.1.2)) z =
          -(juntaAgg k * evalML (conjML (R := ℝ) k.1.1 k.1.2) z) := by
        intro k
        rw [hsmul_ev, hev_cast]
        have hneg : evalML (-conjML (R := ℤ) k.1.1 k.1.2) z =
            -evalML (conjML (R := ℤ) k.1.1 k.1.2) z := by
          have := evalML_sub (0 : MLPoly V ℤ) (conjML (R := ℤ) k.1.1 k.1.2) z
          simpa [evalML_zero] using this
        rw [hneg, Int.cast_neg, ← hev_cast, mapMLIntToReal_conjML]; ring
      simp_rw [hterm_k, Finset.sum_neg_distrib]
      congr 1
      have hjunta_len : ∀ q ∈ π.junta.terms, q.2.length ≤ d := by
        have hfold : ∀ (L : List (ℝ × List (Literal V))) (q : ℝ × List (Literal V)),
            q ∈ L → q.2.length ≤ L.foldr (fun r acc => max r.2.length acc) 0 := by
          intro L q hq; induction L with
          | nil => simp at hq
          | cons a tl ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hq with rfl | hq
            · exact le_max_left _ _
            · exact le_trans (ih hq) (le_max_right _ _)
        exact fun q hq => le_trans (hfold π.junta.terms q hq) hd.2
      have hlist : ∀ L : List (ℝ × List (Literal V)), (∀ q ∈ L, q.2.length ≤ d) →
          (∑ k : JIdx,
            ((L.filter (fun t => termML (R := ℤ) t.2 = conjML (R := ℤ) k.1.1 k.1.2)).map
              Prod.fst).sum * evalML (conjML (R := ℝ) k.1.1 k.1.2) z) =
          (L.map fun p => p.1 * if ∀ l ∈ p.2, Literal.eval z l = true then (1 : ℝ) else 0).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons q tl ih =>
          intro hL
          have hqlen := hL q List.mem_cons_self
          have htl := ih fun r hr => hL r (List.mem_cons_of_mem q hr)
          simp only [List.map_cons, List.sum_cons]
          rcases termML_eq_zero_or_conjML (R := ℤ) q.2 with h0 | ⟨P, N, hdisj, hcard, hEq⟩
          · have hfilt : ∀ k : JIdx,
                (q :: tl).filter (fun t => termML (R := ℤ) t.2 = conjML (R := ℤ) k.1.1 k.1.2) =
                tl.filter (fun t => termML (R := ℤ) t.2 = conjML (R := ℤ) k.1.1 k.1.2) := by
              intro k
              have hne : termML (R := ℤ) q.2 ≠ conjML (R := ℤ) k.1.1 k.1.2 := by
                rw [h0]; exact (conjML_ne_zero k.2.1).symm
              simp [hne]
            have hq0_ev : (if ∀ l ∈ q.2, Literal.eval z l = true then (1 : ℝ) else 0) = 0 := by
              have hz0 := congrArg (fun p => evalML p z) h0
              rw [evalML_termML, evalML_zero] at hz0
              by_cases hcond : ∀ l ∈ q.2, Literal.eval z l = true
              · rw [ite_eq_left hcond] at hz0; exact absurd hz0 one_ne_zero
              · rw [ite_eq_right hcond]
            simp_rw [hfilt]
            rw [htl, hq0_ev, mul_zero, zero_add]
          · let k₀ : JIdx := ⟨(P, N), hdisj, le_trans hcard hqlen⟩
            have hstep : ∀ k : JIdx,
                (((q :: tl).filter (fun t =>
                  termML (R := ℤ) t.2 = conjML (R := ℤ) k.1.1 k.1.2)).map Prod.fst).sum *
                  evalML (conjML (R := ℝ) k.1.1 k.1.2) z =
                (if k = k₀ then q.1 * evalML (conjML (R := ℝ) k₀.1.1 k₀.1.2) z else 0) +
                ((tl.filter (fun t =>
                  termML (R := ℤ) t.2 = conjML (R := ℤ) k.1.1 k.1.2)).map Prod.fst).sum *
                  evalML (conjML (R := ℝ) k.1.1 k.1.2) z := by
              intro k
              rw [List.filter_cons]
              by_cases hkk : k = k₀
              · subst hkk
                have hdec : decide (termML (R := ℤ) q.2 = conjML (R := ℤ) k₀.1.1 k₀.1.2) = true :=
                  decide_eq_true hEq
                rw [hdec]; simp [add_mul]
              · have hne : termML (R := ℤ) q.2 ≠ conjML (R := ℤ) k.1.1 k.1.2 := fun h =>
                  hkk (hconj_inj k₀ k (hEq.symm.trans h)).symm
                have hdec : decide (termML (R := ℤ) q.2 = conjML (R := ℤ) k.1.1 k.1.2) = false :=
                  decide_eq_false hne
                simp [hdec, hkk]
            simp_rw [hstep]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k₀, htl]
            simp only [Finset.mem_univ, ↓reduceIte]
            have hev_k0 : evalML (conjML (R := ℝ) k₀.1.1 k₀.1.2) z =
                if ∀ l ∈ q.2, Literal.eval z l = true then (1 : ℝ) else 0 := by
              rw [← mapMLIntToReal_conjML, hev_cast, ← hEq, evalML_termML]
              by_cases hcond : ∀ l ∈ q.2, Literal.eval z l = true
              · rw [ite_eq_left hcond, ite_eq_left hcond]; simp
              · rw [ite_eq_right hcond, ite_eq_right hcond]; simp
            rw [hev_k0]
      simp only [juntaAgg, ConicalJunta.eval_eq_sum]
      convert hlist π.junta.terms hjunta_len
    rw [hlhs, hrhs, π.refutes z]; ring
  -- Convert `hpoly_eq` to matrix form `A.map Int.cast *ᵥ x = b` over `ℝ`.
  have hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun S => (b S : ℝ) := by
    funext S
    have hcoeff := congrArg (fun p : MLPoly V ℝ => p S.1) hpoly_eq
    rw [finsupp_finset_sum_eval, Finsupp.single_apply] at hcoeff
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply]
    have hsum_eq : (∑ c : Col, (colPoly c S.1 : ℝ) * x c) =
        ∑ c : Col, (x c • mapMLIntToReal (colPoly c)) S.1 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [mapMLIntToReal_eq_mapRange, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply]
      ring
    rw [hsum_eq, hcoeff]
    dsimp only [b]
    by_cases hSe : S.1 = ∅
    · rw [ite_eq_left hSe.symm, ite_eq_left hSe]; simp
    · rw [ite_eq_right (Ne.symm hSe), ite_eq_right hSe]; simp
  -- Apply `Matrix.exists_int_nonneg_mulVec_eq` to obtain small nonnegative integer `L, p`.
  obtain ⟨L, p, hL_pos, hp_nonneg, hAp, hL_le, hp_le⟩ :=
    Matrix.exists_int_nonneg_mulVec_eq (K := ℝ) hA_bound hb_bound hx_nonneg hAx
  -- Bound `(card Col)! * (card Mon * 1^2 + 1)^(card Col) ≤ B`.
  have hcard_mon : Fintype.card Mon ≤ M := card_finset_card_le d
  have hcard_jidx : Fintype.card JIdx ≤ (2 * n + 1) ^ d := card_disjoint_pairs_le d
  have hcard_act : Fintype.card ActPair ≤ (2 * n + 1) ^ (2 * d) := by
    have h1 : Fintype.card ActPair ≤ Fintype.card (JIdx × Mon) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h2 : (n + 1) ^ d ≤ (2 * n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    calc Fintype.card ActPair ≤ Fintype.card JIdx * Fintype.card Mon := by
          simpa [Fintype.card_prod] using h1
      _ ≤ (2 * n + 1) ^ d * (n + 1) ^ d := Nat.mul_le_mul hcard_jidx hcard_mon
      _ ≤ (2 * n + 1) ^ d * (2 * n + 1) ^ d := Nat.mul_le_mul_left _ h2
      _ = (2 * n + 1) ^ (2 * d) := by ring
  have hcard_col : Fintype.card Col ≤ K := by
    have hpow : (2 * n + 1) ^ d ≤ (2 * n + 1) ^ (2 * d) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hcol : Fintype.card Col = 2 * Fintype.card ActPair + Fintype.card JIdx := by
      simp [Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    dsimp only [K]; omega
  have hbound_le :
      (Fintype.card Col)! * (Fintype.card Mon * 1 ^ 2 + 1) ^ Fintype.card Col ≤ B := by
    have h1 : (Fintype.card Col)! ≤ K ! := Nat.factorial_le hcard_col
    have h2 : (Fintype.card Mon * 1 ^ 2 + 1) ^ Fintype.card Col ≤ (M + 1) ^ K :=
      le_trans (Nat.pow_le_pow_left (by simp; omega) _)
        (Nat.pow_le_pow_right (by omega) hcard_col)
    exact Nat.mul_le_mul h1 h2
  have hL_B : L ≤ (B : ℤ) := le_trans hL_le (by exact_mod_cast hbound_le)
  have hp_B : ∀ c : Col, p c ≤ (B : ℤ) := fun c => le_trans (hp_le c) (by exact_mod_cast hbound_le)
  -- Check `∑ c : Col, p c • colPoly c = Finsupp.single ∅ L` in `MLPoly V ℤ`.
  have hcol_deg : ∀ c : Col, degML (colPoly c) ≤ d := by
    intro c
    rcases c with ⟨bSign, ⟨⟨k, U⟩, ⟨hk, hUd⟩⟩⟩ | k
    · have h1 : degML (mulML (Finsupp.single U.1 (1 : ℤ)) (conjML (R := ℤ) k.1.1 k.1.2)) ≤ d := by
        have hmul := degML_mulML_le (Finsupp.single U.1 (1 : ℤ)) (conjML (R := ℤ) k.1.1 k.1.2)
        have hU : degML (Finsupp.single U.1 (1 : ℤ)) ≤ U.1.card := by
          rw [degML_le_iff]; intro S hS
          have := Finsupp.support_single_subset hS; simp only [Finset.mem_singleton] at this
          subst this; exact le_rfl
        have hkdeg : degML (conjML (R := ℤ) k.1.1 k.1.2) ≤
            (φ.get (minLenClause k hk)).length := by
          rw [← (hminLen_spec k hk).2.1]; exact degML_clauseNegML_le _
        dsimp only at hUd
        omega
      cases bSign
      · exact h1
      · dsimp only [colPoly]; rw [degML_le_iff] at h1 ⊢
        intro S hS; exact h1 S (by simpa [Finsupp.support_neg] using hS)
    · dsimp only [colPoly]; rw [degML_le_iff]; intro S hS
      have hS' : S ∈ (conjML (R := ℤ) k.1.1 k.1.2).support := by
        simpa [Finsupp.support_neg] using hS
      exact le_trans (degML_le_iff.mp (degML_conjML_le k.1.1 k.1.2) S hS') k.2.2
  have hML_eq : (∑ c : Col, p c • colPoly c) = Finsupp.single ∅ L := by
    ext S
    rw [finsupp_finset_sum_eval, Finsupp.single_apply]
    by_cases hSc : S.card ≤ d
    · have hrow := congrFun hAp ⟨S, hSc⟩
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, b]
        at hrow
      have hsum : (∑ c : Col, (p c • colPoly c) S) = ∑ c : Col, colPoly c S * p c :=
        Finset.sum_congr rfl fun c _ => by simp only [Finsupp.smul_apply, smul_eq_mul]; ring
      rw [hsum, hrow]
      by_cases hSe : S = ∅
      · rw [ite_eq_left hSe, ite_eq_left hSe.symm]; ring
      · rw [ite_eq_right hSe, ite_eq_right (Ne.symm hSe)]; ring
    · have hne : ∅ ≠ S := by intro h; subst h; exact hSc (by simp)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hc0 : colPoly c S = 0 := by
        by_contra hnz
        have := degML_le_iff.mp (hcol_deg c) S (Finsupp.mem_support_iff.mpr hnz)
        exact hSc this
      simp [Finsupp.smul_apply, hc0]
  -- Assemble `π' : UnarySARefutation φ`.
  let poly' (i : Fin φ.length) : MLPoly V ℤ :=
    ∑ a : ActPair,
      if ∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i then
        Finsupp.single a.1.2.1 (p (Sum.inl (false, a)) - p (Sum.inl (true, a)))
      else 0
  let junta' : IntConicalJunta V :=
    ⟨((L - 1).toNat, []) ::
      (Finset.univ : Finset JIdx).toList.map fun k =>
        ((p (Sum.inr k)).toNat, k.1.1.toList.map (·, true) ++ k.1.2.toList.map (·, false))⟩
  have h_refutes : (∑ i : Fin φ.length, mulML (poly' i) (clauseNegML (φ.get i))) =
      Finsupp.single ∅ 1 + junta'.toMLPoly := by
    apply eq_of_evalML_eq; intro z
    have hML_ev := congrArg (fun q => evalML q z) hML_eq
    rw [evalML_sum, Fintype.sum_sum_type, Fintype.sum_prod_type] at hML_ev
    simp only [Fintype.sum_bool, colPoly] at hML_ev
    have hsmul_z : ∀ (r : ℤ) (q : MLPoly V ℤ), evalML (r • q) z = r * evalML q z := by
      intro r q; simp only [evalML_eq_sum]
      rw [Finsupp.sum_smul_index' (by intro _; simp)]
      simp only [Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    have hneg_z : ∀ (q : MLPoly V ℤ), evalML (-q) z = -evalML q z := fun q => by
      have := evalML_sub (0 : MLPoly V ℤ) q z; simpa [evalML_zero] using this
    have hLHS :
        evalML (∑ i : Fin φ.length, mulML (poly' i) (clauseNegML (φ.get i))) z =
        ∑ a : ActPair,
          (p (Sum.inl (false, a)) - p (Sum.inl (true, a))) *
            evalML (mulML (Finsupp.single a.1.2.1 (1 : ℤ))
              (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)) z := by
      rw [evalML_sum]
      have h1 : ∀ i : Fin φ.length,
          evalML (mulML (poly' i) (clauseNegML (φ.get i))) z =
          ∑ a : ActPair,
            if ∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i then
              (p (Sum.inl (false, a)) - p (Sum.inl (true, a))) *
                evalML (mulML (Finsupp.single a.1.2.1 (1 : ℤ))
                  (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)) z
            else 0 := by
        intro i
        rw [evalML_mulML, evalML_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · rcases h with ⟨hk, rfl⟩
          rw [(hminLen_spec a.1.1 hk).2.1, evalML_single, evalML_mulML, evalML_single, one_mul]
          ring
        · simp [evalML_zero]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases a.2 with ⟨hk, _⟩
      let i₀ := minLenClause a.1.1 hk
      rw [Finset.sum_eq_single i₀]
      · exact ite_eq_left ⟨hk, rfl⟩
      · intro i _ hne
        refine ite_eq_right ?_
        rintro ⟨hk', rfl⟩; exact hne rfl
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    have hRHS :
        evalML (Finsupp.single ∅ (1 : ℤ) + junta'.toMLPoly) z =
        L + ∑ k : JIdx, p (Sum.inr k) * evalML (conjML (R := ℤ) k.1.1 k.1.2) z := by
      rw [evalML_add, evalML_single]
      simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, one_mul]
      simp only [IntConicalJunta.toMLPoly_eq_sum, junta']
      rw [List.map_cons, List.sum_cons, evalML_add, hsmul_z, evalML_termML]
      simp only [List.not_mem_nil, false_implies, implies_true, ↓reduceIte, mul_one]
      have hL1 : ((L - 1).toNat : ℤ) = L - 1 := Int.toNat_of_nonneg (by omega)
      rw [hL1, List.map_map]
      dsimp only [Function.comp_def]
      have hlist_sum : ∀ (L0 : List JIdx),
          evalML ((L0.map fun k =>
            ((p (Sum.inr k)).toNat : ℤ) •
              termML (k.1.1.toList.map (·, true) ++ k.1.2.toList.map (·, false))).sum) z =
          (L0.map fun k => p (Sum.inr k) * evalML (conjML (R := ℤ) k.1.1 k.1.2) z).sum := by
        intro L0; induction L0 with
        | nil => simp [evalML_zero]
        | cons k tl ih =>
          simp only [List.map_cons, List.sum_cons, evalML_add, hsmul_z,
            ← conjML_eq_termML_list k.2.1, Int.toNat_of_nonneg (hp_nonneg (Sum.inr k)), ih]
      have htoList : ∀ (s : Finset JIdx) (g : JIdx → ℤ),
          (s.toList.map g).sum = ∑ k ∈ s, g k := fun s g => by
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
      rw [hlist_sum, htoList]
      ring
    rw [hLHS, hRHS]
    have hML_ev' :
        (∑ a : ActPair,
          (p (Sum.inl (false, a)) - p (Sum.inl (true, a))) *
            evalML (mulML (Finsupp.single a.1.2.1 (1 : ℤ))
              (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)) z) -
        (∑ k : JIdx, p (Sum.inr k) * evalML (conjML (R := ℤ) k.1.1 k.1.2) z) = L := by
      have h1 : (∑ a : ActPair,
            evalML (p (Sum.inl (true, a)) •
              -mulML (Finsupp.single a.1.2.1 (1 : ℤ)) (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)) z) +
          (∑ a : ActPair,
            evalML (p (Sum.inl (false, a)) •
              mulML (Finsupp.single a.1.2.1 (1 : ℤ)) (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)) z) =
          ∑ a : ActPair,
            (p (Sum.inl (false, a)) - p (Sum.inl (true, a))) *
              evalML (mulML (Finsupp.single a.1.2.1 (1 : ℤ))
                (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)) z := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by rw [hsmul_z, hsmul_z, hneg_z]; ring
      have h2 : (∑ k : JIdx, evalML (p (Sum.inr k) • -conjML (R := ℤ) k.1.1 k.1.2) z) =
          -(∑ k : JIdx, p (Sum.inr k) * evalML (conjML (R := ℤ) k.1.1 k.1.2) z) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [hsmul_z, hneg_z]; ring
      rw [h1, h2, evalML_single] at hML_ev
      simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one] at hML_ev
      linarith
    linarith
  have hdeg_pi : (⟨poly', junta', h_refutes⟩ : UnarySARefutation φ).degree ≤ d := by
    simp only [UnarySARefutation.degree_eq_max]
    apply max_le
    · rw [Finset.sup_le_iff]; intro i _
      split_ifs with h0
      · exact Nat.zero_le _
      · suffices ∀ S ∈ (poly' i).support, S.card + (φ.get i).length ≤ d by
          have hne : (poly' i).support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
          rcases hne with ⟨S₀, hS₀⟩
          have hcl : (φ.get i).length ≤ d := by have := this S₀ hS₀; omega
          have hdeg : degML (poly' i) ≤ d - (φ.get i).length :=
            degML_le_iff.mpr fun S hS => by have := this S hS; omega
          omega
        intro S hS
        rw [Finsupp.mem_support_iff, finsupp_finset_sum_eval] at hS
        obtain ⟨a, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
        split_ifs at hne with h
        · rcases h with ⟨hk, rfl⟩
          rw [Finsupp.single_apply] at hne
          split_ifs at hne with hSa
          · rw [← hSa]; rcases a.2 with ⟨hk', hle⟩; exact hle
          · exact absurd rfl hne
        · exact absurd rfl hne
    · have hfold : ∀ L0 : List (ℕ × List (Literal V)), (∀ q ∈ L0, q.2.length ≤ d) →
          L0.foldr (fun q acc => max q.2.length acc) 0 ≤ d := by
        intro L0 hL0; induction L0 with
        | nil => simp
        | cons q tl ih =>
          simp only [List.foldr_cons]
          exact max_le (hL0 q List.mem_cons_self) (ih fun r hr => hL0 r (List.mem_cons_of_mem q hr))
      refine hfold _ fun q hq => ?_
      simp only [junta', List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hq
      rcases hq with rfl | ⟨k, rfl⟩
      · simp
      · simp only [List.length_append, List.length_map, Finset.length_toList]; exact k.2.2
  have hcoeff_pi : ∀ (i : Fin φ.length) (S : Finset V), |poly' i S| ≤ (B : ℤ) := by
    intro i S
    dsimp only [poly']
    rw [finsupp_finset_sum_eval]
    by_cases hex : ∃ a : ActPair, (∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i) ∧ a.1.2.1 = S
    · rcases hex with ⟨a₀, ⟨hk₀, hi₀⟩, hS₀⟩
      rw [Finset.sum_eq_single a₀]
      · rw [ite_eq_left ⟨hk₀, hi₀⟩, Finsupp.single_apply, ite_eq_left hS₀]
        have h1 : 0 ≤ p (Sum.inl (false, a₀)) := hp_nonneg (Sum.inl (false, a₀))
        have h2 : 0 ≤ p (Sum.inl (true, a₀)) := hp_nonneg (Sum.inl (true, a₀))
        have h3 := hp_B (Sum.inl (false, a₀))
        have h4 := hp_B (Sum.inl (true, a₀))
        rw [abs_le]; constructor <;> linarith
      · intro a _ hne
        split_ifs with h
        · rw [Finsupp.single_apply]
          split_ifs with hSa
          · exfalso; apply hne
            rcases h with ⟨hk, hi⟩
            have hconj_eq : conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2 =
                conjML (R := ℤ) a₀.1.1.1.1 a₀.1.1.1.2 := by
              rw [← (hminLen_spec a.1.1 hk).2.1, hi, ← hi₀, (hminLen_spec a₀.1.1 hk₀).2.1]
            exact Subtype.ext (Prod.ext (hconj_inj _ _ hconj_eq)
              (Subtype.ext (hSa.trans hS₀.symm)))
          · rfl
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
    · have h0 : (∑ a : ActPair,
          (if ∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i then
            Finsupp.single a.1.2.1 (p (Sum.inl (false, a)) - p (Sum.inl (true, a))) else 0) S) =
          0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with h
        · rw [Finsupp.single_apply]
          split_ifs with hSa
          · exact absurd ⟨a, h, hSa⟩ hex
          · rfl
        · rfl
      rw [h0]; simp
  have hjunta_pi : ∀ q ∈ junta'.terms, q.1 ≤ B := by
    intro q hq
    simp only [junta', List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hq
    rcases hq with rfl | ⟨k, rfl⟩
    · omega
    · have h1 := hp_nonneg (Sum.inr k); have h2 := hp_B (Sum.inr k); omega
  refine ⟨⟨poly', junta', h_refutes⟩, hdeg_pi, hcoeff_pi, hjunta_pi, ?_⟩
  -- Size bound `≤ 1 + (K + 1) * M ^ 2 * B`.
  simp only [UnarySARefutation.size_eq_add]
  have hsupp_i : ∀ i : Fin φ.length, poly' i ≠ 0 →
      ∃ k : JIdx, ∃ hk : hasClause k, minLenClause k hk = i := by
    intro i hne
    rcases Finsupp.support_nonempty_iff.mpr hne with ⟨S, hS⟩
    rw [Finsupp.mem_support_iff, finsupp_finset_sum_eval] at hS
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    split_ifs at ha with h
    · rcases h with ⟨hk, rfl⟩; exact ⟨a.1.1, hk, rfl⟩
    · exact absurd rfl ha
  let activeI : Finset (Fin φ.length) := Finset.univ.filter fun i => poly' i ≠ 0
  have hactiveI_card : activeI.card ≤ (2 * n + 1) ^ d := by
    let pickK : activeI → JIdx := fun i =>
      Classical.choose (hsupp_i i.1 (Finset.mem_filter.mp i.2).2)
    have hpick_inj : Function.Injective pickK := by
      intro i₁ i₂ hEq
      have h1 := Classical.choose_spec (hsupp_i i₁.1 (Finset.mem_filter.mp i₁.2).2)
      have h2 := Classical.choose_spec (hsupp_i i₂.1 (Finset.mem_filter.mp i₂.2).2)
      rcases h1 with ⟨hk1, heq1⟩; rcases h2 with ⟨hk2, heq2⟩
      apply Subtype.ext
      rw [← heq1, ← heq2]
      change minLenClause (pickK i₁) hk1 = minLenClause (pickK i₂) hk2
      simp [hEq]
    calc activeI.card = Fintype.card activeI := (Fintype.card_coe activeI).symm
      _ ≤ Fintype.card JIdx := Fintype.card_le_of_injective pickK hpick_inj
      _ ≤ (2 * n + 1) ^ d := hcard_jidx
  have hterm1 : (∑ i : Fin φ.length, ∑ S ∈ (poly' i).support,
        (poly' i S).natAbs * unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))) ≤
      (2 * n + 1) ^ d * M * (B * M) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i => poly' i ≠ 0) Finset.univ)]
    · calc ∑ i ∈ activeI, ∑ S ∈ (poly' i).support,
              (poly' i S).natAbs *
                unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))
          ≤ ∑ _i ∈ activeI, M * (B * M) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne : poly' i ≠ 0 := (Finset.mem_filter.mp hi).2
            rcases hsupp_i i hne with ⟨k, hk, rfl⟩
            have hdeg_i : degML (poly' (minLenClause k hk)) + (φ.get (minLenClause k hk)).length ≤
                d := by
              have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
                if poly' j = 0 then 0 else degML (poly' j) + (φ.get j).length)
                (Finset.mem_univ (minLenClause k hk))
              have hle : (if poly' (minLenClause k hk) = 0 then 0
                  else degML (poly' (minLenClause k hk)) + (φ.get (minLenClause k hk)).length) ≤
                  d := le_trans hsup (le_trans (le_max_left _ _) hdeg_pi)
              simpa [hne] using hle
            have hsc : (poly' (minLenClause k hk)).support.card ≤ M := by
              have hsub : (poly' (minLenClause k hk)).support ⊆
                  (Finset.univ : Finset Mon).image Subtype.val := by
                intro S hS
                exact Finset.mem_image.mpr
                  ⟨⟨S, by have := degML_le_iff.mp le_rfl S hS; omega⟩, Finset.mem_univ _, rfl⟩
              calc (poly' (minLenClause k hk)).support.card
                  ≤ ((Finset.univ : Finset Mon).image Subtype.val).card := Finset.card_le_card hsub
                _ ≤ (Finset.univ : Finset Mon).card := Finset.card_image_le
                _ = Fintype.card Mon := Finset.card_univ
                _ ≤ M := hcard_mon
            calc ∑ S ∈ (poly' (minLenClause k hk)).support,
                    (poly' (minLenClause k hk) S).natAbs *
                      unaryNormML (mulML (Finsupp.single S 1)
                        (clauseNegML (φ.get (minLenClause k hk))))
                ≤ ∑ _S ∈ (poly' (minLenClause k hk)).support, (B * M) := by
                  refine Finset.sum_le_sum fun S hS => ?_
                  have hB1 : (poly' (minLenClause k hk) S).natAbs ≤ B :=
                    Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hcoeff_pi _ S)
                  have hU1 : unaryNormML (mulML (Finsupp.single S 1)
                      (clauseNegML (φ.get (minLenClause k hk)))) ≤ M := by
                    rw [(hminLen_spec k hk).2.1]
                    have hmul_deg : degML (mulML (Finsupp.single S (1 : ℤ))
                        (conjML (R := ℤ) k.1.1 k.1.2)) ≤ d := by
                      have h1 := degML_mulML_le (Finsupp.single S (1 : ℤ))
                        (conjML (R := ℤ) k.1.1 k.1.2)
                      have h2 : degML (Finsupp.single S (1 : ℤ)) ≤ S.card := by
                        rw [degML_le_iff]; intro T hT
                        have := Finsupp.support_single_subset hT
                        simp only [Finset.mem_singleton] at this; subst this; exact le_rfl
                      have h3 : degML (conjML (R := ℤ) k.1.1 k.1.2) ≤
                          (φ.get (minLenClause k hk)).length := by
                        rw [← (hminLen_spec k hk).2.1]; exact degML_clauseNegML_le _
                      have h4 : S.card ≤ degML (poly' (minLenClause k hk)) :=
                        degML_le_iff.mp le_rfl S hS
                      omega
                    simpa [M] using unaryNormML_le_of_degML_le_coeff_le (B := 1) hmul_deg
                      (mulML_single_conjML_coeff_abs_le_one S k.1.1 k.1.2 k.2.1)
                  exact Nat.mul_le_mul hB1 hU1
              _ = (poly' (minLenClause k hk)).support.card * (B * M) := by simp
              _ ≤ M * (B * M) := Nat.mul_le_mul_right _ hsc
        _ = activeI.card * (M * (B * M)) := by simp
        _ ≤ (2 * n + 1) ^ d * (M * (B * M)) := Nat.mul_le_mul_right _ hactiveI_card
        _ = (2 * n + 1) ^ d * M * (B * M) := by ring
    · intro i _ hnot
      have h0 : poly' i = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot
      simp [h0]
  have hterm2 : (junta'.terms.map fun q => q.1 * unaryNormML (termML q.2)).sum ≤
      B + (2 * n + 1) ^ d * (B * M) := by
    dsimp only [junta']
    rw [List.map_cons, List.sum_cons, List.map_map]
    dsimp only [Function.comp_def]
    have hnil : unaryNormML (termML ([] : List (Literal V))) = 1 := by
      simp [termML_nil, unaryNormML_eq_sum]
    rw [hnil, mul_one]
    have hL1 : (L - 1).toNat ≤ B := by omega
    have hlist_le : ∀ (L0 : List JIdx),
        (L0.map fun k => (p (Sum.inr k)).toNat *
          unaryNormML (termML (k.1.1.toList.map (·, true) ++ k.1.2.toList.map (·, false)))).sum ≤
        L0.length * (B * M) := by
      intro L0; induction L0 with
      | nil => simp
      | cons k tl ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hp1 : (p (Sum.inr k)).toNat ≤ B := by
          have := hp_nonneg (Sum.inr k); have := hp_B (Sum.inr k); omega
        have hu1 : unaryNormML (termML (k.1.1.toList.map (·, true) ++
            k.1.2.toList.map (·, false))) ≤ M := by
          rw [← conjML_eq_termML_list k.2.1]
          simpa [M] using unaryNormML_le_of_degML_le_coeff_le (B := 1)
            (le_trans (degML_conjML_le k.1.1 k.1.2) k.2.2) (conjML_coeff_abs_le_one k.2.1)
        have hmul := Nat.mul_le_mul hp1 hu1
        omega
    have hlen : (Finset.univ : Finset JIdx).toList.length ≤ (2 * n + 1) ^ d := by
      simpa [Finset.length_toList] using hcard_jidx
    have h2 := le_trans (hlist_le _) (Nat.mul_le_mul_right _ hlen)
    omega
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hMleM2 : M ≤ M ^ 2 := by nlinarith
  have h1leM2 : 1 ≤ M ^ 2 := by nlinarith
  have hpow_le : (2 * n + 1) ^ d ≤ (2 * n + 1) ^ (2 * d) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfinal : (2 * n + 1) ^ d * M * (B * M) + (B + (2 * n + 1) ^ d * (B * M)) ≤
      (K + 1) * M ^ 2 * B := by
    have h1 : (2 * n + 1) ^ d * M * (B * M) = (2 * n + 1) ^ d * (M ^ 2 * B) := by ring
    have h2 : (2 * n + 1) ^ d * (B * M) ≤ (2 * n + 1) ^ d * (M ^ 2 * B) := by
      have : B * M ≤ M ^ 2 * B := by rw [mul_comm B M]; exact Nat.mul_le_mul_right B hMleM2
      exact Nat.mul_le_mul_left _ this
    have h3 : B ≤ M ^ 2 * B := Nat.le_mul_of_pos_left B (by omega)
    have h4 : 2 * (2 * n + 1) ^ d ≤ K := by dsimp only [K]; omega
    have h5 : (2 * (2 * n + 1) ^ d + 1) * (M ^ 2 * B) ≤ (K + 1) * (M ^ 2 * B) :=
      Nat.mul_le_mul_right _ (by omega)
    have h6 : (2 * (2 * n + 1) ^ d + 1) * (M ^ 2 * B) =
        (2 * n + 1) ^ d * (M ^ 2 * B) + (2 * n + 1) ^ d * (M ^ 2 * B) + M ^ 2 * B := by ring
    have h7 : (K + 1) * (M ^ 2 * B) = (K + 1) * M ^ 2 * B := by ring
    omega
  omega

/-! ## Theorem A.2: Small-coefficient `ℤ`-Nullstellensatz (`main.tex:1868-1886`) -/

private theorem mulML_eq_sum_support {V : Type*} [DecidableEq V]
    (q r : MLPoly V ℤ) :
    mulML q r = ∑ S ∈ q.support, q S • mulML (Finsupp.single S 1) r := by
  apply eq_of_evalML_eq; intro z
  rw [evalML_mulML, evalML_sum]
  conv_lhs => arg 1; rw [evalML_eq_sum]
  rw [Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsmul : ∀ (c : ℤ) (p : MLPoly V ℤ), evalML (c • p) z = c * evalML p z := by
    intro c p; simp only [evalML_eq_sum]
    rw [Finsupp.sum_smul_index' (by intro _; simp)]
    simp only [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [hsmul, evalML_mulML, evalML_single, one_mul]; ring

/-- **Theorem A.2 (`main.tex:1868-1886`)**: If a CNF formula `φ` on `n = Fintype.card V` variables
admits a degree-`d` `ℤ`-Nullstellensatz refutation (`UnaryNSRefutation φ`), then it admits a
degree-`d` `ℤ`-Nullstellensatz refutation in which every multiplier coefficient has magnitude at
most `((2 * n + 1) ^ (2 * d) + 1) * ((n + 1) ^ d)! = exp(n^{O(d)})`. -/
public theorem theorem_ns_coeff_ub {V : Type*} [Fintype V] [DecidableEq V]
    {φ : CNF V} (π : UnaryNSRefutation φ) :
    let d := π.degree
    let n := Fintype.card V
    let K := (2 * n + 1) ^ (2 * d)
    let M := (n + 1) ^ d
    let B := (K + 1) * Nat.factorial M
    ∃ π' : UnaryNSRefutation φ,
      π'.degree ≤ d ∧
      (∀ (i : Fin φ.length) (S : Finset V), |(π'.poly i) S| ≤ (B : ℤ)) ∧
      π'.size ≤ 1 + K * M ^ 2 * B := by
  classical
  intro d n K M B
  let Mon := { S : Finset V // S.card ≤ d }
  let JIdx := { p : Finset V × Finset V // Disjoint p.1 p.2 ∧ p.1.card + p.2.card ≤ d }
  let hasClause (k : JIdx) : Prop :=
    ∃ i : Fin φ.length, (φ.get i).length ≤ d ∧
      clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2
  let minLenClause (k : JIdx) (hk : hasClause k) : Fin φ.length :=
    let s := Finset.univ.filter fun i : Fin φ.length =>
      (φ.get i).length ≤ d ∧ clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2
    have hs : s.Nonempty := by
      rcases hk with ⟨i, h1, h2⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩
    Classical.choose (Finset.exists_min_image s (fun i => (φ.get i).length) hs)
  have hminLen_spec : ∀ (k : JIdx) (hk : hasClause k),
      (φ.get (minLenClause k hk)).length ≤ d ∧
      clauseNegML (R := ℤ) (φ.get (minLenClause k hk)) = conjML (R := ℤ) k.1.1 k.1.2 ∧
      ∀ i : Fin φ.length, (φ.get i).length ≤ d →
        clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2 →
        (φ.get (minLenClause k hk)).length ≤ (φ.get i).length := by
    intro k hk
    let s := Finset.univ.filter fun i : Fin φ.length =>
      (φ.get i).length ≤ d ∧ clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k.1.1 k.1.2
    have hs : s.Nonempty := by
      rcases hk with ⟨i, h1, h2⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩
    have hsp := Classical.choose_spec (Finset.exists_min_image s (fun i => (φ.get i).length) hs)
    have hmem := Finset.mem_filter.mp hsp.1
    exact ⟨hmem.2.1, hmem.2.2, fun i hi1 hi2 =>
      hsp.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1, hi2⟩)⟩
  let ActPair := { p : JIdx × Mon //
    ∃ hk : hasClause p.1, p.2.1.card + (φ.get (minLenClause p.1 hk)).length ≤ d }
  let colPoly (a : ActPair) : MLPoly V ℤ :=
    mulML (Finsupp.single a.1.2.1 1) (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)
  let A : Matrix Mon ActPair ℤ := Matrix.of fun S a => colPoly a S.1
  let b : Mon → ℤ := fun S => if S.1 = ∅ then 1 else 0
  have hA_bound : ∀ (S : Mon) (a : ActPair), |A S a| ≤ (1 : ℕ) := fun S a => by
    simpa [A, colPoly] using
      mulML_single_conjML_coeff_abs_le_one a.1.2.1 a.1.1.1.1 a.1.1.1.2 a.1.1.2.1 S.1
  have hb_bound : ∀ S : Mon, |b S| ≤ (1 : ℕ) := fun S => by dsimp only [b]; split_ifs <;> simp
  have hconj_inj : ∀ k₁ k₂ : JIdx,
      conjML (R := ℤ) k₁.1.1 k₁.1.2 = conjML (R := ℤ) k₂.1.1 k₂.1.2 → k₁ = k₂ := by
    intro k₁ k₂ hEq
    have hev : ∀ z : V → Bool,
        ((∀ v ∈ k₁.1.1, z v = true) ∧ (∀ v ∈ k₁.1.2, z v = false)) ↔
        ((∀ v ∈ k₂.1.1, z v = true) ∧ (∀ v ∈ k₂.1.2, z v = false)) := by
      intro z
      have h := congrArg (fun p => evalML p z) hEq
      rw [evalML_conjML k₁.2.1, evalML_conjML k₂.2.1] at h
      by_cases h1 : (∀ v ∈ k₁.1.1, z v = true) ∧ (∀ v ∈ k₁.1.2, z v = false) <;>
        by_cases h2 : (∀ v ∈ k₂.1.1, z v = true) ∧ (∀ v ∈ k₂.1.2, z v = false)
      · exact iff_of_true h1 h2
      · rw [ite_eq_left h1, ite_eq_right h2] at h; exact absurd h one_ne_zero
      · rw [ite_eq_right h1, ite_eq_left h2] at h; exact absurd h zero_ne_one
      · exact iff_of_false h1 h2
    apply Subtype.ext; apply Prod.ext
    · ext v; constructor <;> intro hv <;> by_contra hnot
      · let z : V → Bool := fun w => if w = v then false else decide (w ∈ k₂.1.1)
        have hz2 : (∀ w ∈ k₂.1.1, z w = true) ∧ (∀ w ∈ k₂.1.2, z w = false) :=
          ⟨fun w hw => by have hne : w ≠ v := fun h => hnot (h ▸ hw); simp [z, hne, hw],
           fun w hw => by
             dsimp only [z]; split_ifs
             · rfl
             · have hnw : w ∉ k₂.1.1 := fun h => Finset.disjoint_left.mp k₂.2.1 h hw
               simp [hnw]⟩
        have := ((hev z).mpr hz2).1 v hv; simp [z] at this
      · let z : V → Bool := fun w => if w = v then false else decide (w ∈ k₁.1.1)
        have hz1 : (∀ w ∈ k₁.1.1, z w = true) ∧ (∀ w ∈ k₁.1.2, z w = false) :=
          ⟨fun w hw => by have hne : w ≠ v := fun h => hnot (h ▸ hw); simp [z, hne, hw],
           fun w hw => by
             dsimp only [z]; split_ifs
             · rfl
             · have hnw : w ∉ k₁.1.1 := fun h => Finset.disjoint_left.mp k₁.2.1 h hw
               simp [hnw]⟩
        have := ((hev z).mp hz1).1 v hv; simp [z] at this
    · ext v; constructor <;> intro hv <;> by_contra hnot
      · let z : V → Bool := fun w => if w = v then true else decide (w ∈ k₂.1.1)
        have hz2 : (∀ w ∈ k₂.1.1, z w = true) ∧ (∀ w ∈ k₂.1.2, z w = false) :=
          ⟨fun w hw => by dsimp only [z]; split_ifs <;> simp [hw],
           fun w hw => by
             have hne : w ≠ v := fun h => hnot (h ▸ hw)
             have hnw : w ∉ k₂.1.1 := fun h => Finset.disjoint_left.mp k₂.2.1 h hw
             simp [z, hne, hnw]⟩
        have := ((hev z).mpr hz2).2 v hv; simp [z] at this
      · let z : V → Bool := fun w => if w = v then true else decide (w ∈ k₁.1.1)
        have hz1 : (∀ w ∈ k₁.1.1, z w = true) ∧ (∀ w ∈ k₁.1.2, z w = false) :=
          ⟨fun w hw => by dsimp only [z]; split_ifs <;> simp [hw],
           fun w hw => by
             have hne : w ≠ v := fun h => hnot (h ▸ hw)
             have hnw : w ∉ k₁.1.1 := fun h => Finset.disjoint_left.mp k₁.2.1 h hw
             simp [z, hne, hnw]⟩
        have := ((hev z).mp hz1).2 v hv; simp [z] at this
  have hpi_deg : ∀ i : Fin φ.length, π.poly i ≠ 0 → degML (π.poly i) + (φ.get i).length ≤ d := by
    intro i hne
    have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
      if π.poly j = 0 then 0 else degML (π.poly j) + (φ.get j).length) (Finset.mem_univ i)
    have h1 : (if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length) ≤ d := hsup
    simpa [hne] using h1
  let x : ActPair → ℤ := fun a =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin φ.length =>
        (φ.get i).length ≤ d ∧
        clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2),
      π.poly i a.1.2.1
  have hpoly_eq : (∑ a : ActPair, x a • colPoly a) = Finsupp.single ∅ 1 := by
    rw [← π.refutes]
    apply eq_of_evalML_eq; intro z
    rw [evalML_sum, evalML_sum]
    have hsmul_z : ∀ (r : ℤ) (q : MLPoly V ℤ), evalML (r • q) z = r * evalML q z := by
      intro r q; simp only [evalML_eq_sum]
      rw [Finsupp.sum_smul_index' (by intro _; simp)]
      simp only [Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    have hlhs :
        (∑ a : ActPair, evalML (x a • colPoly a) z) =
        ∑ i : Fin φ.length, ∑ a : ActPair,
          if (φ.get i).length ≤ d ∧
              clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2 then
            π.poly i a.1.2.1 * evalML (colPoly a) z
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsmul_z]; dsimp only [x]; rw [Finset.sum_mul, Finset.sum_filter]
    rw [hlhs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalML_mulML]
    by_cases hp0 : π.poly i = 0
    · simp [hp0, evalML_zero]
    · have hdeg_i := hpi_deg i hp0
      have hlen_i : (φ.get i).length ≤ d := by omega
      rcases termML_eq_zero_or_conjML (R := ℤ) ((φ.get i).map Std.Sat.Literal.negate) with
        hcz | ⟨P, N, hdisj, hcard, hkEq⟩
      · have hcz' : clauseNegML (R := ℤ) (φ.get i) = 0 := hcz
        rw [hcz', evalML_zero, mul_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with hc
        · exact absurd hc.2.symm (conjML_ne_zero a.1.1.2.1)
        · rfl
      · let k₀ : JIdx := ⟨(P, N), hdisj, le_trans (by simpa using hcard) hlen_i⟩
        have hk₀ : clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) k₀.1.1 k₀.1.2 := hkEq
        have hhas : hasClause k₀ := ⟨i, hlen_i, hk₀⟩
        have hmin_le : (φ.get (minLenClause k₀ hhas)).length ≤ (φ.get i).length :=
          (hminLen_spec k₀ hhas).2.2 i hlen_i hk₀
        let f : Mon → ℤ := fun S =>
          π.poly i S.1 * (evalML (Finsupp.single S.1 (1 : ℤ)) z *
            evalML (conjML (R := ℤ) k₀.1.1 k₀.1.2) z)
        have hpi_ev : evalML (π.poly i) z * evalML (clauseNegML (R := ℤ) (φ.get i)) z =
            ∑ S : Mon, f S := by
          rw [hk₀]; simp only [evalML_eq_sum]; rw [Finsupp.sum, Finset.sum_mul]
          have hsub : (π.poly i).support ⊆ Finset.univ.image (Subtype.val : Mon → Finset V) := by
            intro S hS
            have hSc : S.card ≤ d := by have := degML_le_iff.mp le_rfl S hS; omega
            exact Finset.mem_image.mpr ⟨⟨S, hSc⟩, Finset.mem_univ _, rfl⟩
          rw [Finset.sum_subset hsub]
          · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
            refine Finset.sum_congr rfl fun S _ => by
              dsimp only [f]; rw [evalML_single, one_mul, mul_assoc]; rfl
          · intro S _ hnot; simp [Finsupp.notMem_support_iff.mp hnot]
        let sMon : Finset Mon := Finset.univ.filter fun S : Mon =>
          S.1.card + (φ.get (minLenClause k₀ hhas)).length ≤ d
        let sAct : Finset ActPair := Finset.univ.filter fun a : ActPair => a.1.1 = k₀
        have hmon_eq : (∑ S : Mon, f S) = ∑ S ∈ sMon, f S := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
          have hgt : d < S.1.card + (φ.get (minLenClause k₀ hhas)).length := by
            simp only [sMon, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have h0 : π.poly i S.1 = 0 := by
            by_contra hne
            have := degML_le_iff.mp le_rfl S.1 (Finsupp.mem_support_iff.mpr hne); omega
          simp [f, h0]
        have himg : sAct.image (fun a : ActPair => a.1.2) = sMon := by
          ext S; simp only [Finset.mem_image, sAct, sMon, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨a, ha, rfl⟩; rcases a.2 with ⟨hk, hle⟩; simpa [ha] using hle
          · intro hS; exact ⟨⟨(k₀, S), ⟨hhas, hS⟩⟩, rfl, rfl⟩
        have hinj : Set.InjOn (fun a : ActPair => a.1.2) (sAct : Set ActPair) := by
          intro a₁ ha₁ a₂ ha₂ hEq
          exact Subtype.ext (Prod.ext
            ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm) hEq)
        rw [hpi_ev, hmon_eq, ← himg, Finset.sum_image hinj, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hak : a.1.1 = k₀
        · rw [hak]
          rw [ite_eq_left ⟨hlen_i, hk₀⟩, ite_eq_left rfl]
          dsimp only [colPoly, f]; rw [hak, evalML_mulML]
        · have hnc : ¬ ((φ.get i).length ≤ d ∧
              clauseNegML (R := ℤ) (φ.get i) = conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2) := by
            rintro ⟨_, hEq⟩; rw [hk₀] at hEq; exact hak (hconj_inj _ _ hEq).symm
          rw [ite_eq_right hnc, ite_eq_right hak]
  have hAx : A *ᵥ x = b := by
    funext S
    have hcoeff := congrArg (fun q : MLPoly V ℤ => q S.1) hpoly_eq
    rw [finsupp_finset_sum_eval, Finsupp.single_apply] at hcoeff
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    have hsum : (∑ a : ActPair, colPoly a S.1 * x a) = ∑ a : ActPair, (x a • colPoly a) S.1 :=
      Finset.sum_congr rfl fun a _ => by simp only [Finsupp.smul_apply, smul_eq_mul]; ring
    rw [hsum, hcoeff]
    dsimp only [b]
    by_cases hSe : S.1 = ∅
    · rw [ite_eq_left hSe.symm, ite_eq_left hSe]
    · rw [ite_eq_right (Ne.symm hSe), ite_eq_right hSe]
  obtain ⟨y, hAy, hy_le⟩ := exists_int_mulVec_eq_small hA_bound hb_bound hAx
  have hcard_mon : Fintype.card Mon ≤ M := card_finset_card_le d
  have hcard_jidx : Fintype.card JIdx ≤ (2 * n + 1) ^ d := card_disjoint_pairs_le d
  have hcard_act : Fintype.card ActPair ≤ K := by
    have h1 : Fintype.card ActPair ≤ Fintype.card (JIdx × Mon) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h2 : (n + 1) ^ d ≤ (2 * n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    calc Fintype.card ActPair ≤ Fintype.card JIdx * Fintype.card Mon := by
          simpa [Fintype.card_prod] using h1
      _ ≤ (2 * n + 1) ^ d * (n + 1) ^ d := Nat.mul_le_mul hcard_jidx hcard_mon
      _ ≤ (2 * n + 1) ^ d * (2 * n + 1) ^ d := Nat.mul_le_mul_left _ h2
      _ = K := by dsimp only [K]; ring
  have hy_B : ∀ a : ActPair, |y a| ≤ (B : ℤ) := fun a => by
    refine le_trans (hy_le a) ?_
    have hle : (Fintype.card ActPair + 1) * (Fintype.card Mon)! * 1 ^ Fintype.card Mon ≤ B := by
      simp only [one_pow, mul_one]
      exact Nat.mul_le_mul (by omega) (Nat.factorial_le hcard_mon)
    exact_mod_cast hle
  have hcol_deg : ∀ a : ActPair, degML (colPoly a) ≤ d := by
    intro a; rcases a.2 with ⟨hk, hUd⟩
    have hmul := degML_mulML_le (Finsupp.single a.1.2.1 (1 : ℤ))
      (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2)
    have hU : degML (Finsupp.single a.1.2.1 (1 : ℤ)) ≤ a.1.2.1.card := by
      rw [degML_le_iff]; intro S hS
      have := Finsupp.support_single_subset hS; simp only [Finset.mem_singleton] at this
      subst this; exact le_rfl
    have hkdeg : degML (conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2) ≤
        (φ.get (minLenClause a.1.1 hk)).length := by
      rw [← (hminLen_spec a.1.1 hk).2.1]; exact degML_clauseNegML_le _
    dsimp only [colPoly]
    omega
  have hML_y : (∑ a : ActPair, y a • colPoly a) = Finsupp.single ∅ 1 := by
    ext S
    rw [finsupp_finset_sum_eval, Finsupp.single_apply]
    by_cases hSc : S.card ≤ d
    · have hrow := congrFun hAy ⟨S, hSc⟩
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b] at hrow
      have hsum : (∑ a : ActPair, (y a • colPoly a) S) = ∑ a : ActPair, colPoly a S * y a :=
        Finset.sum_congr rfl fun a _ => by simp only [Finsupp.smul_apply, smul_eq_mul]; ring
      rw [hsum, hrow]
      by_cases hSe : S = ∅
      · rw [ite_eq_left hSe, ite_eq_left hSe.symm]
      · rw [ite_eq_right hSe, ite_eq_right (Ne.symm hSe)]
    · have hne : ∅ ≠ S := by intro h; subst h; exact hSc (by simp)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun a _ => ?_
      have ha0 : colPoly a S = 0 := by
        by_contra hnz
        exact hSc (degML_le_iff.mp (hcol_deg a) S (Finsupp.mem_support_iff.mpr hnz))
      simp [Finsupp.smul_apply, ha0]
  let poly' (i : Fin φ.length) : MLPoly V ℤ :=
    ∑ a : ActPair,
      if ∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i then Finsupp.single a.1.2.1 (y a) else 0
  have h_refutes : (∑ i : Fin φ.length, mulML (poly' i) (clauseNegML (φ.get i))) =
      Finsupp.single ∅ 1 := by
    rw [← hML_y]; apply eq_of_evalML_eq; intro z
    rw [evalML_sum, evalML_sum]
    have hsmul_z : ∀ (r : ℤ) (q : MLPoly V ℤ), evalML (r • q) z = r * evalML q z := by
      intro r q; simp only [evalML_eq_sum]
      rw [Finsupp.sum_smul_index' (by intro _; simp)]
      simp only [Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    have h1 : ∀ i : Fin φ.length,
        evalML (mulML (poly' i) (clauseNegML (φ.get i))) z =
        ∑ a : ActPair,
          if ∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i then
            y a * evalML (colPoly a) z
          else 0 := by
      intro i; rw [evalML_mulML, evalML_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rcases h with ⟨hk, rfl⟩
        rw [(hminLen_spec a.1.1 hk).2.1, evalML_single]
        dsimp only [colPoly]; rw [evalML_mulML, evalML_single, one_mul]; ring
      · simp [evalML_zero]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsmul_z]; rcases a.2 with ⟨hk, _⟩
    let i₀ := minLenClause a.1.1 hk
    rw [Finset.sum_eq_single i₀]
    · exact ite_eq_left ⟨hk, rfl⟩
    · intro i _ hne; refine ite_eq_right ?_; rintro ⟨hk', rfl⟩; exact hne rfl
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hdeg_pi : (⟨poly', h_refutes⟩ : UnaryNSRefutation φ).degree ≤ d := by
    simp only [UnaryNSRefutation.degree_eq_sup]
    rw [Finset.sup_le_iff]; intro i _
    split_ifs with h0
    · exact Nat.zero_le _
    · suffices ∀ S ∈ (poly' i).support, S.card + (φ.get i).length ≤ d by
        rcases Finsupp.support_nonempty_iff.mpr h0 with ⟨S₀, hS₀⟩
        have hcl : (φ.get i).length ≤ d := by have := this S₀ hS₀; omega
        have hdeg : degML (poly' i) ≤ d - (φ.get i).length :=
          degML_le_iff.mpr fun S hS => by have := this S hS; omega
        omega
      intro S hS
      rw [Finsupp.mem_support_iff, finsupp_finset_sum_eval] at hS
      obtain ⟨a, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
      split_ifs at hne with h
      · rcases h with ⟨hk, rfl⟩
        rw [Finsupp.single_apply] at hne
        split_ifs at hne with hSa
        · rw [← hSa]; rcases a.2 with ⟨hk', hle⟩; exact hle
        · exact absurd rfl hne
      · exact absurd rfl hne
  have hcoeff_pi : ∀ (i : Fin φ.length) (S : Finset V), |poly' i S| ≤ (B : ℤ) := by
    intro i S
    dsimp only [poly']; rw [finsupp_finset_sum_eval]
    by_cases hex : ∃ a : ActPair, (∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i) ∧ a.1.2.1 = S
    · rcases hex with ⟨a₀, ⟨hk₀, hi₀⟩, hS₀⟩
      rw [Finset.sum_eq_single a₀]
      · rw [ite_eq_left ⟨hk₀, hi₀⟩, Finsupp.single_apply, ite_eq_left hS₀]; exact hy_B a₀
      · intro a _ hne
        split_ifs with h
        · rw [Finsupp.single_apply]
          split_ifs with hSa
          · exfalso; apply hne
            rcases h with ⟨hk, hi⟩
            have hconj_eq : conjML (R := ℤ) a.1.1.1.1 a.1.1.1.2 =
                conjML (R := ℤ) a₀.1.1.1.1 a₀.1.1.1.2 := by
              rw [← (hminLen_spec a.1.1 hk).2.1, hi, ← hi₀, (hminLen_spec a₀.1.1 hk₀).2.1]
            exact Subtype.ext (Prod.ext (hconj_inj _ _ hconj_eq)
              (Subtype.ext (hSa.trans hS₀.symm)))
          · rfl
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
    · have h0 : (∑ a : ActPair,
          (if ∃ hk : hasClause a.1.1, minLenClause a.1.1 hk = i then
            Finsupp.single a.1.2.1 (y a) else 0) S) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with h
        · rw [Finsupp.single_apply]
          split_ifs with hSa
          · exact absurd ⟨a, h, hSa⟩ hex
          · rfl
        · rfl
      rw [h0]; simp
  refine ⟨⟨poly', h_refutes⟩, hdeg_pi, hcoeff_pi, ?_⟩
  simp only [UnaryNSRefutation.size_eq_add_sum]
  have hsupp_i : ∀ i : Fin φ.length, poly' i ≠ 0 →
      ∃ k : JIdx, ∃ hk : hasClause k, minLenClause k hk = i := by
    intro i hne
    rcases Finsupp.support_nonempty_iff.mpr hne with ⟨S, hS⟩
    rw [Finsupp.mem_support_iff, finsupp_finset_sum_eval] at hS
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    split_ifs at ha with h
    · rcases h with ⟨hk, rfl⟩; exact ⟨a.1.1, hk, rfl⟩
    · exact absurd rfl ha
  let activeI : Finset (Fin φ.length) := Finset.univ.filter fun i => poly' i ≠ 0
  have hactiveI_card : activeI.card ≤ (2 * n + 1) ^ d := by
    let pickK : activeI → JIdx := fun i =>
      Classical.choose (hsupp_i i.1 (Finset.mem_filter.mp i.2).2)
    have hpick_inj : Function.Injective pickK := by
      intro i₁ i₂ hEq
      have h1 := Classical.choose_spec (hsupp_i i₁.1 (Finset.mem_filter.mp i₁.2).2)
      have h2 := Classical.choose_spec (hsupp_i i₂.1 (Finset.mem_filter.mp i₂.2).2)
      rcases h1 with ⟨hk1, heq1⟩; rcases h2 with ⟨hk2, heq2⟩
      apply Subtype.ext; rw [← heq1, ← heq2]
      change minLenClause (pickK i₁) hk1 = minLenClause (pickK i₂) hk2
      simp [hEq]
    calc activeI.card = Fintype.card activeI := (Fintype.card_coe activeI).symm
      _ ≤ Fintype.card JIdx := Fintype.card_le_of_injective pickK hpick_inj
      _ ≤ (2 * n + 1) ^ d := hcard_jidx
  have hsum_le : (∑ i : Fin φ.length, unaryNormML (mulML (poly' i) (clauseNegML (φ.get i)))) ≤
      (2 * n + 1) ^ d * (M ^ 2 * B) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i => poly' i ≠ 0) Finset.univ)]
    · calc ∑ i ∈ activeI, unaryNormML (mulML (poly' i) (clauseNegML (φ.get i)))
          ≤ ∑ _i ∈ activeI, M ^ 2 * B := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne : poly' i ≠ 0 := (Finset.mem_filter.mp hi).2
            rcases hsupp_i i hne with ⟨k, hk, rfl⟩
            have hdeg_i : degML (poly' (minLenClause k hk)) + (φ.get (minLenClause k hk)).length ≤
                d := by
              have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
                if poly' j = 0 then 0 else degML (poly' j) + (φ.get j).length)
                (Finset.mem_univ (minLenClause k hk))
              have hle : (if poly' (minLenClause k hk) = 0 then 0
                  else degML (poly' (minLenClause k hk)) + (φ.get (minLenClause k hk)).length) ≤
                  d := le_trans hsup hdeg_pi
              simpa [hne] using hle
            have hmul_deg : degML (mulML (poly' (minLenClause k hk))
                (clauseNegML (φ.get (minLenClause k hk)))) ≤ d := by
              have h1 := degML_mulML_le (poly' (minLenClause k hk))
                (clauseNegML (R := ℤ) (φ.get (minLenClause k hk)))
              have h2 := degML_clauseNegML_le (R := ℤ) (φ.get (minLenClause k hk))
              omega
            have hmul_coeff : ∀ U : Finset V,
                |mulML (poly' (minLenClause k hk)) (clauseNegML (φ.get (minLenClause k hk))) U| ≤
                ((M * B : ℕ) : ℤ) := by
              intro U
              have hEq : mulML (poly' (minLenClause k hk))
                  (clauseNegML (φ.get (minLenClause k hk))) =
                  ∑ S ∈ (poly' (minLenClause k hk)).support,
                    (poly' (minLenClause k hk) S) •
                      mulML (Finsupp.single S (1 : ℤ)) (conjML (R := ℤ) k.1.1 k.1.2) := by
                rw [(hminLen_spec k hk).2.1]
                exact mulML_eq_sum_support _ _
              rw [hEq, finsupp_finset_sum_eval]
              have hsc : (poly' (minLenClause k hk)).support.card ≤ M := by
                have hsub : (poly' (minLenClause k hk)).support ⊆
                    (Finset.univ : Finset Mon).image Subtype.val := by
                  intro S hS
                  exact Finset.mem_image.mpr
                    ⟨⟨S, by have := degML_le_iff.mp le_rfl S hS; omega⟩, Finset.mem_univ _, rfl⟩
                calc (poly' (minLenClause k hk)).support.card
                    ≤ ((Finset.univ : Finset Mon).image Subtype.val).card :=
                      Finset.card_le_card hsub
                  _ ≤ (Finset.univ : Finset Mon).card := Finset.card_image_le
                  _ = Fintype.card Mon := Finset.card_univ
                  _ ≤ M := hcard_mon
              calc |∑ S ∈ (poly' (minLenClause k hk)).support,
                      ((poly' (minLenClause k hk) S) •
                        mulML (Finsupp.single S (1 : ℤ)) (conjML (R := ℤ) k.1.1 k.1.2)) U|
                  ≤ ∑ S ∈ (poly' (minLenClause k hk)).support,
                      |((poly' (minLenClause k hk) S) •
                        mulML (Finsupp.single S (1 : ℤ)) (conjML (R := ℤ) k.1.1 k.1.2)) U| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _S ∈ (poly' (minLenClause k hk)).support, (B : ℤ) := by
                    refine Finset.sum_le_sum fun S _ => ?_
                    rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]
                    have h1 := hcoeff_pi (minLenClause k hk) S
                    have h2 := mulML_single_conjML_coeff_abs_le_one S k.1.1 k.1.2 k.2.1 U
                    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg B)
                    linarith
                _ = ((poly' (minLenClause k hk)).support.card : ℤ) * (B : ℤ) := by simp
                _ ≤ (M : ℤ) * (B : ℤ) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hsc) (Nat.cast_nonneg B)
                _ = ((M * B : ℕ) : ℤ) := by push_cast; rfl
            have hu := unaryNormML_le_of_degML_le_coeff_le hmul_deg hmul_coeff
            have hM_eq : (Fintype.card V + 1) ^ d = M := rfl
            rw [hM_eq] at hu
            have : M * (M * B) = M ^ 2 * B := by ring
            omega
        _ = activeI.card * (M ^ 2 * B) := by simp
        _ ≤ (2 * n + 1) ^ d * (M ^ 2 * B) := Nat.mul_le_mul_right _ hactiveI_card
    · intro i _ hnot
      have h0 : poly' i = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot
      have hm0 : mulML (0 : MLPoly V ℤ) (clauseNegML (φ.get i)) = 0 := by
        apply eq_of_evalML_eq; intro z; simp [evalML_mulML, evalML_zero]
      rw [h0, hm0]; simp [unaryNormML_eq_sum]
  have hpow : (2 * n + 1) ^ d ≤ K := Nat.pow_le_pow_right (by omega) (by omega)
  have hle : (2 * n + 1) ^ d * (M ^ 2 * B) ≤ K * M ^ 2 * B := by
    calc (2 * n + 1) ^ d * (M ^ 2 * B) ≤ K * (M ^ 2 * B) := Nat.mul_le_mul_right _ hpow
      _ = K * M ^ 2 * B := by ring
  omega

end

end Papers.arxiv_2205_02168
