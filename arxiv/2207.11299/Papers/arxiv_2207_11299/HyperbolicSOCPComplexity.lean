module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2207_11299.HyperbolicSOCP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity of Rank-Constrained SOCP (Section 4.1.2, Theorem 4.2)

Formalizes **Theorem 4.2** (`socp:rank:hardness`) of Zhen Dai and Lek-Heng Lim,
*"Rank-Constrained Hyperbolic Programming"* (`arXiv:2207.11299`): for every constant `s ≥ 0`,
rank-constrained SOCP with rank constraint `rank(x) ≤ k + s` (`ratRankSOCPLanguage s`) is
$\mathrm{NP}$-hard, via a polynomial-time many-one reduction from `SimpleMaxCut` using
`canonicalPSDBasis` and `s` strictly-inactive padding constraints `‖[y_p]‖₂ ≤ 2` with `y_p = 1`.

## Main declarations

- `Papers.arxiv_2207_11299.RatSOCPConstraint`,
  `Papers.arxiv_2207_11299.encRatSOCPConstraint`,
  `Papers.arxiv_2207_11299.RatRankSOCPInstance`,
  `Papers.arxiv_2207_11299.encRatRankSOCPInstance`,
  `Papers.arxiv_2207_11299.ratRankSOCPLanguage`,
  `Papers.arxiv_2207_11299.rankSOCP_npHard`,
  `Papers.arxiv_2207_11299.hyperbolicSOCP_nondegenerate_witness`.

## Source correspondence

- `main.tex` (Section 4.1.2, lines 1405–1460).
-/

@[expose] public section

namespace Papers.arxiv_2207_11299

open Matrix Turing.MultiTapeTM
open scoped BigOperators

/-! ### Rational rank-constrained SOCP instances, encoding, and helpers -/

/-- A single rational second-order cone constraint `‖A x + b‖₂ ≤ cᵀ x + d`. -/
structure RatSOCPConstraint where
  /-- Matrix `A ∈ ℚ^{m_i × n}`. -/ rows : List (List ℚ)
  /-- Offset vector `b ∈ ℚ^{m_i}`. -/ rhsVec : List ℚ
  /-- Linear coefficient vector `c ∈ ℚ^n`. -/ cVec : List ℚ
  /-- Scalar offset `d ∈ ℚ`. -/ dVal : ℚ

/-- Canonical binary encoding of `RatSOCPConstraint`. -/
enc_structure encRatSOCPConstraint : RatSOCPConstraint where
  rows : (encList (encList encRat)), rhsVec : (encList encRat),
  cVec : (encList encRat), dVal : encRat

attribute [local fun_prop] encRatSOCPConstraint_rows_polyTime encRatSOCPConstraint_rhsVec_polyTime
  encRatSOCPConstraint_cVec_polyTime encRatSOCPConstraint_dVal_polyTime
  encRatSOCPConstraint_mk_polyTime

/-- A rational rank-constrained SOCP optimization instance (decision form `objᵀ x ≤ threshold`). -/
structure RatRankSOCPInstance where
  /-- Number of variables `n` (encoded in unary). -/ numVars : ℕ
  /-- Objective vector `obj ∈ ℚ^n`. -/ obj : List ℚ
  /-- Second-order cone constraints (`k = socpCons.length`). -/ socpCons : List RatSOCPConstraint
  /-- Linear equality matrix `F ∈ ℚ^{m × n}`. -/ eqRows : List (List ℚ)
  /-- Linear equality right-hand side `g ∈ ℚ^m`. -/ eqRhs : List ℚ
  /-- Decision threshold `γ ∈ ℚ`. -/ threshold : ℚ

/-- Canonical binary encoding of `RatRankSOCPInstance`. -/
enc_structure encRatRankSOCPInstance : RatRankSOCPInstance where
  numVars : encUnary, obj : (encList encRat), socpCons : (encList encRatSOCPConstraint),
  eqRows : (encList (encList encRat)), eqRhs : (encList encRat), threshold : encRat

attribute [local fun_prop]
  encRatRankSOCPInstance_numVars_polyTime encRatRankSOCPInstance_obj_polyTime
  encRatRankSOCPInstance_socpCons_polyTime encRatRankSOCPInstance_eqRows_polyTime
  encRatRankSOCPInstance_eqRhs_polyTime encRatRankSOCPInstance_threshold_polyTime
  encRatRankSOCPInstance_mk_polyTime

/-- Decode a `List ℚ` into `Fin n → ℝ` (zero-padded). -/
def realVecOfList (n : ℕ) (v : List ℚ) : Fin n → ℝ := fun j ↦ ((v.getD j.1 0 : ℚ) : ℝ)

/-- Coordinate evaluation of `realVecOfList n v`. -/
theorem realVecOfList_apply (n : ℕ) (v : List ℚ) (j : Fin n) :
    realVecOfList n v j = ((v.getD j.1 0 : ℚ) : ℝ) := rfl

/-- Decode a `List (List ℚ)` into `Matrix (Fin m) (Fin n) ℝ` (zero-padded). -/
def realRectMatOfList (m n : ℕ) (rows : List (List ℚ)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (((rows.getD i.1 []).getD j.1 0 : ℚ) : ℝ)

/-- Entrywise evaluation of `realRectMatOfList m n rows`. -/
theorem realRectMatOfList_apply (m n : ℕ) (rows : List (List ℚ)) (i : Fin m) (j : Fin n) :
    realRectMatOfList m n rows i j = (((rows.getD i.1 []).getD j.1 0 : ℚ) : ℝ) := rfl

/-- Decision language for rank-constrained SOCP with rank bound `rank(x) ≤ k + s`
(`k = I.socpCons.length`). -/
def ratRankSOCPLanguage (s : ℕ) : Set RatRankSOCPInstance :=
  {I | ∃ x : Fin I.numVars → ℝ,
    IsRankSOCPFeasible
      (ms := fun i : Fin I.socpCons.length ↦ (I.socpCons[i.1]).rows.length)
      (fun i ↦ realRectMatOfList _ I.numVars (I.socpCons[i.1]).rows)
      (fun i ↦ realVecOfList _ (I.socpCons[i.1]).rhsVec)
      (fun i ↦ realVecOfList I.numVars (I.socpCons[i.1]).cVec)
      (fun i ↦ ((I.socpCons[i.1]).dVal : ℝ))
      (realRectMatOfList I.eqRows.length I.numVars I.eqRows)
      (realVecOfList I.eqRows.length I.eqRhs)
      (I.socpCons.length + s) x ∧
    realVecOfList I.numVars I.obj ⬝ᵥ x ≤ (I.threshold : ℝ)}

/-- Rational entry `(canonicalPSDBasis n ℓ)[r, c] = ∑_k V[r, k] V[c, k]`. -/
def canonicalPSDBasisRat (n ℓ r c : ℕ) : ℚ :=
  ((List.range n).countP fun k ↦
    canonicalPSDFactorBit n ℓ r k && canonicalPSDFactorBit n ℓ c k : ℕ)

theorem canonicalPSDBasisRat_eq (n : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) (r c : Fin n) :
    (canonicalPSDBasisRat n ℓ.1 r.1 c.1 : ℝ) = canonicalPSDBasis n ℓ r c := by
  dsimp only [canonicalPSDBasisRat]
  rw [canonicalPSDBasis_def]; dsimp only
  rw [Matrix.mul_apply, List.countP_eq_length_filter]
  have hsum :
      (∑ k : Fin n, ((canonicalPSDFactor n ℓ).map (Int.cast : ℤ → ℝ)) r k *
        ((canonicalPSDFactor n ℓ).map (Int.cast : ℤ → ℝ))ᵀ k c) =
      ((Finset.univ.filter fun k : Fin n ↦
        canonicalPSDFactorBit n ℓ.1 r.1 k.1 = true ∧
          canonicalPSDFactorBit n ℓ.1 c.1 k.1 = true).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.map_apply, canonicalPSDFactor_apply]
    cases canonicalPSDFactorBit n ℓ.1 r.1 k.1 <;> cases canonicalPSDFactorBit n ℓ.1 c.1 k.1 <;>
      simp
  rw [hsum]
  norm_cast
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  refine Finset.card_bij (fun k hk ↦ ⟨k, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk; exact hk.1⟩) ?_ ?_ ?_
  · intro k hk
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Bool.and_eq_true_iff.mp hk.2).1, (Bool.and_eq_true_iff.mp hk.2).2⟩
  · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
  · intro k hk
    rw [Finset.mem_filter] at hk
    refine ⟨k.1, ?_, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨k.2, Bool.and_eq_true_iff.mpr ⟨hk.2.1, hk.2.2⟩⟩

/-- Shared matrix-block summation lemma for `(x, X, t, y) : Fin (n + n * n + 1 + s) → ℝ`. -/
theorem sum_fin_matrix_block {n s : ℕ} (g : ℕ → ℕ → ℝ) (z : Fin (n + n * n + 1 + s) → ℝ) :
    (∑ idx : Fin (n + n * n + 1 + s),
      (if n ≤ idx.1 ∧ idx.1 < n + n * n then g ((idx.1 - n) / n) ((idx.1 - n) % n) else 0) *
        z idx) =
    ∑ r : Fin n, ∑ c : Fin n,
      g r.1 c.1 * z ⟨n + r.1 * n + c.1, by have hr := r.2; have hc := c.2; nlinarith⟩ := by
  classical
  have h1 :
      (∑ idx : Fin (n + n * n + 1 + s),
        (if n ≤ idx.1 ∧ idx.1 < n + n * n then g ((idx.1 - n) / n) ((idx.1 - n) % n) else 0) *
          z idx) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin (n + n * n + 1 + s) ↦
          n ≤ idx.1 ∧ idx.1 < n + n * n),
        g ((idx.1 - n) / n) ((idx.1 - n) % n) * z idx := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> simp
  rw [h1, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun (p : Fin n × Fin n) _ ↦
      ⟨n + p.1.1 * n + p.2.1, by have hr := p.1.2; have hc := p.2.2; nlinarith⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨r, c⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp; omega, ?_⟩
    have hr := r.2; have hc := c.2; simp; nlinarith
  · rintro ⟨r₁, c₁⟩ _ ⟨r₂, c₂⟩ _ h
    have hval : n + r₁.1 * n + c₁.1 = n + r₂.1 * n + c₂.1 := congrArg Fin.val h
    have hmul : r₁.1 * n + c₁.1 = r₂.1 * n + c₂.1 := by omega
    have hdiv : r₁.1 = r₂.1 := by
      have h1 := Nat.mul_add_div (show 0 < n by omega) r₁.1 c₁.1
      have h2 := Nat.mul_add_div (show 0 < n by omega) r₂.1 c₂.1
      rw [Nat.div_eq_of_lt c₁.2, add_zero] at h1
      rw [Nat.div_eq_of_lt c₂.2, add_zero] at h2
      have h3 : (n * r₁.1 + c₁.1) / n = (n * r₂.1 + c₂.1) / n := by
        rw [Nat.mul_comm n r₁.1, Nat.mul_comm n r₂.1, hmul]
      omega
    have hmod : c₁.1 = c₂.1 := by rw [hdiv] at hmul; omega
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  · intro idx hidx
    rw [Finset.mem_filter] at hidx
    have hsub : idx.1 - n < n * n := by omega
    have hn_pos : 0 < n := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; omega
    refine ⟨(⟨(idx.1 - n) / n, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hsub)⟩,
      ⟨(idx.1 - n) % n, Nat.mod_lt _ hn_pos⟩), Finset.mem_univ _, ?_⟩
    ext; dsimp only
    have hdm := Nat.div_add_mod (idx.1 - n) n
    rw [Nat.mul_comm] at hdm; omega
  · rintro ⟨r, c⟩ _
    have hn_pos : 0 < n := by have := r.2; omega
    have hsub : n + r.1 * n + c.1 - n = n * r.1 + c.1 := by rw [Nat.mul_comm]; omega
    have hdiv : (n * r.1 + c.1) / n = r.1 := by
      rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : (n * r.1 + c.1) % n = c.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
    simp [hsub, hdiv, hmod]

/-- Shared vector-block summation lemma for `(x, X, t, y) : Fin (n + n * n + 1 + s) → ℝ`. -/
theorem sum_fin_vec_block {n s : ℕ} (g : ℕ → ℝ) (z : Fin (n + n * n + 1 + s) → ℝ) :
    (∑ idx : Fin (n + n * n + 1 + s), (if idx.1 < n then g idx.1 else 0) * z idx) =
    ∑ i : Fin n, g i.1 * z ⟨i.1, by omega⟩ := by
  classical
  have h1 :
      (∑ idx : Fin (n + n * n + 1 + s), (if idx.1 < n then g idx.1 else 0) * z idx) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin (n + n * n + 1 + s) ↦ idx.1 < n),
        g idx.1 * z idx := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> simp
  rw [h1]
  symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (n + n * n + 1 + s) → ℕ) h)
  · intro idx hidx
    rw [Finset.mem_filter] at hidx
    exact ⟨⟨idx.1, hidx.2⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rfl

/-- Build the `ℓ`-th SOCP constraint of the Max-Cut $\to$ rank-`(k + s)` SOCP reduction. -/
def maxCutSOCPMainConstraint (n s ℓ : ℕ) : RatSOCPConstraint :=
  let N := n + n * n + 1 + s
  let row0 : List ℚ := (List.range N).map fun idx ↦
    if decide (n ≤ idx) && decide (idx < n + n * n) then
      canonicalPSDBasisRat n ℓ ((idx - n) / n) ((idx - n) % n)
    else 0
  let vRows : List (List ℚ) := (List.range n).map fun j ↦
    (List.range N).map fun idx ↦
      if decide (idx < n) && canonicalPSDFactorBit n ℓ idx j then (2 : ℚ) else 0
  let rhsVec : List ℚ := (-1 : ℚ) :: List.replicate n (0 : ℚ)
  ⟨row0 :: vRows, rhsVec, row0, (1 : ℚ)⟩

/-- Build a single padding SOCP constraint `‖[y_p]‖₂ ≤ 2` (`p < s`) contributing `2` to the rank. -/
def maxCutSOCPPadConstraint (n s p : ℕ) : RatSOCPConstraint :=
  let N := n + n * n + 1 + s
  let idxY := n + n * n + 1 + p
  let row : List ℚ := (List.range N).map fun idx ↦ if decide (idx = idxY) then (1 : ℚ) else 0
  ⟨[row], [(0 : ℚ)], List.replicate N (0 : ℚ), (2 : ℚ)⟩

/-- Shared equality-constraint rows for the Max-Cut `(x, X, t, y)` encoding (`s` padding vars). -/
def maxCutLiftEqRows (G : Cslib.Complexity.Graph) (s : ℕ) : List (List ℚ) :=
  let n := G.distinctVertices.length
  let N := n + n * n + 1 + s
  let symRows : List (List ℚ) :=
    (List.range n).flatMap fun r ↦
      ((List.range n).filter fun c ↦ decide (r < c)).map fun c ↦
        (List.range N).map fun idx ↦
          if decide (idx = n + r * n + c) then (1 : ℚ)
          else if decide (idx = n + c * n + r) then (-1 : ℚ)
          else 0
  let diagRows : List (List ℚ) :=
    (List.range n).map fun i ↦
      (List.range N).map fun idx ↦ if decide (idx = n + i * n + i) then (1 : ℚ) else 0
  let objEqRow : List ℚ :=
    (List.range N).map fun idx ↦
      if decide (n ≤ idx) && decide (idx < n + n * n) then
        let i := (idx - n) / n
        let j := (idx - n) % n
        if decide (i = j) then
          let deg : ℕ := (List.range n).countP fun q ↦
            !decide (q = i) && simpleMaxCutAdjBool G i q
          Neg.neg ((deg : ℚ) / 4)
        else if simpleMaxCutAdjBool G i j then (1 / 4 : ℚ) else 0
      else if decide (idx = n + n * n) then (-1 : ℚ)
      else 0
  let padEqRows : List (List ℚ) :=
    (List.range s).map fun p ↦
      (List.range N).map fun idx ↦ if decide (idx = n + n * n + 1 + p) then (1 : ℚ) else 0
  symRows ++ diagRows ++ [objEqRow] ++ padEqRows

/-- Shared equality-constraint RHS vector corresponding to `maxCutLiftEqRows G s`. -/
def maxCutLiftEqRhs (G : Cslib.Complexity.Graph) (s : ℕ) : List ℚ :=
  let n := G.distinctVertices.length
  let symLen := ((List.range n).flatMap fun r ↦
    ((List.range n).filter fun c ↦ decide (r < c)).map fun c ↦ (r, c)).length
  List.replicate symLen (0 : ℚ) ++ List.replicate n (1 : ℚ) ++ [(0 : ℚ)] ++
    List.replicate s (1 : ℚ)

/-- Polynomial-time many-one reduction from `SimpleMaxCut` to `ratRankSOCPLanguage s`
(Example 4.2 + Theorem 4.2). -/
def simpleMaxCutToRankSOCP (s : ℕ) (I : SimpleMaxCutInstance) : RatRankSOCPInstance :=
  let n := I.graph.distinctVertices.length
  let k := 1 + n * (n + 1) / 2
  let N := n + n * n + 1 + s
  let obj : List ℚ := (List.range N).map fun idx ↦
    if decide (idx = n + n * n) then (1 : ℚ) else 0
  let mainCons : List RatSOCPConstraint :=
    (List.range k).map fun ℓ ↦ maxCutSOCPMainConstraint n s ℓ
  let padCons : List RatSOCPConstraint :=
    (List.range s).map fun p ↦ maxCutSOCPPadConstraint n s p
  ⟨N, obj, mainCons ++ padCons, maxCutLiftEqRows I.graph s, maxCutLiftEqRhs I.graph s,
    -(I.bound : ℚ)⟩

section PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encRatRankSOCPInstance encRatSOCPConstraint
  Cslib.Complexity.encSimpleMaxCut Cslib.Complexity.encGraph
  encRat encIntBin encNat encUnary encPair encList encBool encBits simpleMaxCutAdjBool

theorem computableInPolyTime_canonicalPSDBasisRat :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ canonicalPSDBasisRat p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encRat := by
  unfold canonicalPSDBasisRat
  let enc4 := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hcnt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
        (List.range p.1.1).countP fun k ↦
          canonicalPSDFactorBit p.1.1 p.1.2 p.2.1 k &&
            canonicalPSDFactorBit p.1.1 p.1.2 p.2.2 k)
      enc4 encUnary := by
    refine countPWithInput (by fun_prop) ?_
    let enc5 := encPair enc4 encUnary
    have hbit1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
          canonicalPSDFactorBit q.1.1.1 q.1.1.2 q.1.2.1 q.2) enc5 encBool := by
      have harg : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ ((q.1.1.1, q.1.1.2), (q.1.2.1, q.2)))
          enc5 (encPair (encPair encNat encNat) (encPair encNat encNat)) :=
        ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))).prod
          ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop)))
      exact computableInPolyTime_canonicalPSDFactorBit.comp harg
    have hbit2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
          canonicalPSDFactorBit q.1.1.1 q.1.1.2 q.1.2.2 q.2) enc5 encBool := by
      have harg : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ ((q.1.1.1, q.1.1.2), (q.1.2.2, q.2)))
          enc5 (encPair (encPair encNat encNat) (encPair encNat encNat)) :=
        ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))).prod
          ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop)))
      exact computableInPolyTime_canonicalPSDFactorBit.comp harg
    exact bool_and' hbit1 hbit2
  exact rat_natCast.comp (unary_to_binary.comp hcnt)

private theorem computableInPolyTime_maxCutSOCPMainConstraint (s : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ maxCutSOCPMainConstraint p.1 s p.2)
      (encPair encUnary encUnary) encRatSOCPConstraint := by
  unfold maxCutSOCPMainConstraint
  let enc2 := encPair encUnary encUnary
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 + p.1 * p.1 + 1 + s) enc2 encUnary := by
    fun_prop
  have hrow0 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        (List.range (p.1 + p.1 * p.1 + 1 + s)).map fun idx ↦
          if decide (p.1 ≤ idx) && decide (idx < p.1 + p.1 * p.1) then
            canonicalPSDBasisRat p.1 p.2 ((idx - p.1) / p.1) ((idx - p.1) % p.1)
          else 0)
      enc2 (encList encRat) := by
    refine mapWithInput (range.comp hN) ?_
    have hq11 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1)
        (encPair enc2 encUnary) encUnary := by fun_prop
    have hq12 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
        (encPair enc2 encUnary) encUnary := by fun_prop
    have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2)
        (encPair enc2 encUnary) encUnary := by fun_prop
    have hq11_b := unary_to_binary.comp hq11
    have hsub_b := binary_sub' (unary_to_binary.comp hq2) hq11_b
    have hdiv : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ (q.2 - q.1.1) / q.1.1) (encPair enc2 encUnary) encUnary :=
      (binary_min_unary' hq2 (binary_div' hsub_b hq11_b)).of_enc_eq fun q ↦
        congrArg encUnary (Nat.min_eq_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).symm
    have hmod : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ (q.2 - q.1.1) % q.1.1) (encPair enc2 encUnary) encUnary :=
      (binary_min_unary' hq2 (binary_mod' hsub_b hq11_b)).of_enc_eq fun q ↦
        congrArg encUnary (Nat.min_eq_right ((Nat.mod_le _ _).trans (Nat.sub_le _ _))).symm
    have hbasis := computableInPolyTime_canonicalPSDBasisRat.comp
      ((hq11.prod hq12).prod (hdiv.prod hmod))
    exact ite' (by fun_prop) hbasis (const 0)
  have hvRows : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        (List.range p.1).map fun j ↦
          (List.range (p.1 + p.1 * p.1 + 1 + s)).map fun idx ↦
            if decide (idx < p.1) && canonicalPSDFactorBit p.1 p.2 idx j then (2 : ℚ) else 0)
      enc2 (encList (encList encRat)) := by
    refine mapWithInput (by fun_prop) ?_
    refine mapWithInput (range.comp (hN.comp (fst _ _))) ?_
    have hbit : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ canonicalPSDFactorBit q.1.1.1 q.1.1.2 q.2 q.1.2)
        (encPair (encPair enc2 encUnary) encUnary) encBool := by
      have harg : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.1.1.2), (q.2, q.1.2)))
          (encPair (encPair enc2 encUnary) encUnary)
          (encPair (encPair encNat encNat) (encPair encNat encNat)) :=
        ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))).prod
          ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop)))
      exact computableInPolyTime_canonicalPSDFactorBit.comp harg
    exact ite' (bool_and' (by fun_prop) hbit) (const 2) (const 0)
  have hrows := (cons _).comp (hrow0.prod hvRows)
  have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) enc2 encUnary := by fun_prop
  have hrhs : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (-1 : ℚ) :: List.replicate p.1 0)
      enc2 (encList encRat) :=
    (cons encRat).comp ((const (-1 : ℚ)).prod (replicate hp1 (const 0)))
  exact encRatSOCPConstraint_mk_polyTime hrows hrhs hrow0 (const 1)

private theorem computableInPolyTime_maxCutSOCPPadConstraint (s : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ maxCutSOCPPadConstraint p.1 s p.2)
      (encPair encUnary encUnary) encRatSOCPConstraint := by
  unfold maxCutSOCPPadConstraint
  let enc2 := encPair encUnary encUnary
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 + p.1 * p.1 + 1 + s) enc2 encUnary := by
    fun_prop
  have hrow : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        (List.range (p.1 + p.1 * p.1 + 1 + s)).map fun idx ↦
          if decide (idx = p.1 + p.1 * p.1 + 1 + p.2) then (1 : ℚ) else 0)
      enc2 (encList encRat) := by
    refine mapWithInput (range.comp hN) ?_
    exact ite' (by fun_prop) (const 1) (const 0)
  exact encRatSOCPConstraint_mk_polyTime
    ((cons _).comp (hrow.prod (const []))) (const [(0 : ℚ)]) (replicate hN (const 0)) (const 2)

theorem computableInPolyTime_maxCutLiftEqRows (s : ℕ) :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ maxCutLiftEqRows G s)
      Cslib.Complexity.encGraph (encList (encList encRat)) := by
  unfold maxCutLiftEqRows
  let encG := Cslib.Complexity.encGraph
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encG encUnary := by fun_prop
  have hN : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        G.distinctVertices.length + G.distinctVertices.length * G.distinctVertices.length + 1 + s)
      encG encUnary := by fun_prop
  have hsymRows : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        let n := G.distinctVertices.length
        let N := n + n * n + 1 + s
        (List.range n).flatMap fun r ↦
          ((List.range n).filter fun c ↦ decide (r < c)).map fun c ↦
            (List.range N).map fun idx ↦
              if decide (idx = n + r * n + c) then (1 : ℚ)
              else if decide (idx = n + c * n + r) then (-1 : ℚ) else 0)
      encG (encList (encList encRat)) := by
    refine flatMapWithInput (range.comp hn) ?_
    refine mapWithInput (filterWithInput (by fun_prop) (by fun_prop)) ?_
    refine mapWithInput (range.comp (hN.comp ((fst _ _).comp (fst _ _)))) ?_
    exact ite' (by fun_prop) (const 1) (ite' (by fun_prop) (const (-1)) (const 0))
  have hdiagRows : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        let n := G.distinctVertices.length
        let N := n + n * n + 1 + s
        (List.range n).map fun i ↦
          (List.range N).map fun idx ↦ if decide (idx = n + i * n + i) then (1 : ℚ) else 0)
      encG (encList (encList encRat)) := by
    refine mapWithInput (range.comp hn) ?_
    refine mapWithInput (range.comp (hN.comp (fst _ _))) ?_
    exact ite' (by fun_prop) (const 1) (const 0)
  have hobjEqRow : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        let n := G.distinctVertices.length
        let N := n + n * n + 1 + s
        (List.range N).map fun idx ↦
          if decide (n ≤ idx) && decide (idx < n + n * n) then
            let i := (idx - n) / n
            let j := (idx - n) % n
            if decide (i = j) then
              let deg : ℕ := (List.range n).countP fun q ↦
                !decide (q = i) && simpleMaxCutAdjBool G i q
              Neg.neg ((deg : ℚ) / 4)
            else if simpleMaxCutAdjBool G i j then (1 / 4 : ℚ) else 0
          else if decide (idx = n + n * n) then (-1 : ℚ) else 0)
      encG (encList encRat) := by
    refine mapWithInput (range.comp hN) ?_
    have hp_len : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ p.1.distinctVertices.length)
        (encPair encG encUnary) encUnary := by fun_prop
    have hp2 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ ↦ p.2)
        (encPair encG encUnary) encUnary := by fun_prop
    have hlen_b := unary_to_binary.comp hp_len
    have hsub_b := binary_sub' (unary_to_binary.comp hp2) hlen_b
    have hi : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          (p.2 - p.1.distinctVertices.length) / p.1.distinctVertices.length)
        (encPair encG encUnary) encUnary :=
      (binary_min_unary' hp2 (binary_div' hsub_b hlen_b)).of_enc_eq fun p ↦
        congrArg encUnary (Nat.min_eq_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).symm
    have hj : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          (p.2 - p.1.distinctVertices.length) % p.1.distinctVertices.length)
        (encPair encG encUnary) encUnary :=
      (binary_min_unary' hp2 (binary_mod' hsub_b hlen_b)).of_enc_eq fun p ↦
        congrArg encUnary (Nat.min_eq_right ((Nat.mod_le _ _).trans (Nat.sub_le _ _))).symm
    have hdeg : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          let n := p.1.distinctVertices.length
          let i := (p.2 - n) / n
          (List.range n).countP fun q ↦ !decide (q = i) && simpleMaxCutAdjBool p.1 i q)
        (encPair encG encUnary) encUnary := by
      refine countPWithInput (by fun_prop) ?_
      have hq : ComputableInPolyTime (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ r.2)
          (encPair (encPair encG encUnary) encUnary) encUnary := by fun_prop
      have h1 : ComputableInPolyTime
          (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            !decide (r.2 = (r.1.2 - r.1.1.distinctVertices.length) /
              r.1.1.distinctVertices.length))
          (encPair (encPair encG encUnary) encUnary) encBool :=
        bool_not.comp ((unary_beq hq (hi.comp (fst (encPair encG encUnary) encUnary))).of_enc_eq
          fun r ↦ congrArg encBool (Bool.eq_iff_iff.mpr (by simp)))
      have h2 := computableInPolyTime_simpleMaxCutAdjBool.comp
        ((by fun_prop : ComputableInPolyTime (fun r : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          r.1.1) _ _).prod ((hi.comp (fst (encPair encG encUnary) encUnary)).prod hq))
      exact bool_and' h1 h2
    have hdiag_v := rat_neg' (rat_div' (rat_natCast.comp (unary_to_binary.comp hdeg)) (const 4))
    have hadj_ij := computableInPolyTime_simpleMaxCutAdjBool.comp
      ((by fun_prop : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ ↦ p.1) _ _).prod
        (hi.prod hj))
    have heq_ij : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          decide ((p.2 - p.1.distinctVertices.length) / p.1.distinctVertices.length =
            (p.2 - p.1.distinctVertices.length) % p.1.distinctVertices.length))
        (encPair encG encUnary) encBool :=
      (unary_beq hi hj).of_enc_eq fun p ↦ congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    have hbranch := ite' heq_ij hdiag_v (ite' hadj_ij (const (1 / 4 : ℚ)) (const 0))
    exact ite' (by fun_prop) hbranch (ite' (by fun_prop) (const (-1)) (const 0))
  have hpadEqRows : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        let n := G.distinctVertices.length
        let N := n + n * n + 1 + s
        (List.range s).map fun p ↦
          (List.range N).map fun idx ↦ if decide (idx = n + n * n + 1 + p) then (1 : ℚ) else 0)
      encG (encList (encList encRat)) := by
    have hrange : ComputableInPolyTime (fun _ : Cslib.Complexity.Graph ↦ List.range s)
        encG (encList encUnary) := const (List.range s)
    refine mapWithInput hrange ?_
    refine mapWithInput (range.comp (hN.comp (fst _ _))) ?_
    exact ite' (by fun_prop) (const 1) (const 0)
  exact (listAppend _).comp
    (((listAppend _).comp
      (((listAppend _).comp (hsymRows.prod hdiagRows)).prod
        ((cons _).comp (hobjEqRow.prod (const []))))).prod hpadEqRows)

theorem computableInPolyTime_maxCutLiftEqRhs (s : ℕ) :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ maxCutLiftEqRhs G s)
      Cslib.Complexity.encGraph (encList encRat) := by
  unfold maxCutLiftEqRhs
  let encG := Cslib.Complexity.encGraph
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encG encUnary := by fun_prop
  have hsymPairs : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        let n := G.distinctVertices.length
        (List.range n).flatMap fun r ↦
          ((List.range n).filter fun c ↦ decide (r < c)).map fun c ↦ (r, c))
      encG (encList (encPair encUnary encUnary)) := by
    refine flatMapWithInput (range.comp hn) ?_
    refine mapWithInput (filterWithInput (by fun_prop) (by fun_prop)) ?_
    fun_prop
  exact (listAppend _).comp
    (((listAppend _).comp
      (((listAppend _).comp
        ((replicate ((length_list _).comp hsymPairs) (const 0)).prod
          (replicate hn (const 1)))).prod (const [(0 : ℚ)]))).prod
      (const (List.replicate s (1 : ℚ))))

private theorem computableInPolyTime_simpleMaxCutToRankSOCP (s : ℕ) :
    ComputableInPolyTime (simpleMaxCutToRankSOCP s)
      Cslib.Complexity.encSimpleMaxCut encRatRankSOCPInstance := by
  unfold simpleMaxCutToRankSOCP
  let encI := Cslib.Complexity.encSimpleMaxCut
  have hn : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦ I.graph.distinctVertices.length) encI encUnary := by
    fun_prop
  have hk : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        1 + I.graph.distinctVertices.length * (I.graph.distinctVertices.length + 1) / 2)
      encI encUnary := by
    have hbin := binary_div'
      (binary_mul' (unary_to_binary.comp hn) (binary_add' (unary_to_binary.comp hn) (const 1)))
      (const 2)
    have htri := (binary_min_unary' (by fun_prop : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        I.graph.distinctVertices.length * (I.graph.distinctVertices.length + 1)) encI encUnary)
      hbin).of_enc_eq fun I ↦ congrArg encUnary (Nat.min_eq_right (Nat.div_le_self _ _)).symm
    exact unary_add' (const 1) htri
  have hN : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        I.graph.distinctVertices.length +
          I.graph.distinctVertices.length * I.graph.distinctVertices.length + 1 + s)
      encI encUnary := by fun_prop
  have hobj : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let n := I.graph.distinctVertices.length
        (List.range (n + n * n + 1 + s)).map fun idx ↦
          if decide (idx = n + n * n) then (1 : ℚ) else 0)
      encI (encList encRat) := by
    refine mapWithInput (range.comp hN) ?_
    exact ite' (by fun_prop) (const 1) (const 0)
  have hmainCons : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let n := I.graph.distinctVertices.length
        (List.range (1 + n * (n + 1) / 2)).map fun ℓ ↦ maxCutSOCPMainConstraint n s ℓ)
      encI (encList encRatSOCPConstraint) := by
    refine mapWithInput (range.comp hk) ?_
    exact (computableInPolyTime_maxCutSOCPMainConstraint s).comp
      ((hn.comp (fst _ _)).prod (snd _ _))
  have hpadCons : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let n := I.graph.distinctVertices.length
        (List.range s).map fun p ↦ maxCutSOCPPadConstraint n s p)
      encI (encList encRatSOCPConstraint) := by
    have hrange : ComputableInPolyTime (fun _ : SimpleMaxCutInstance ↦ List.range s)
        encI (encList encUnary) := const (List.range s)
    refine mapWithInput hrange ?_
    exact (computableInPolyTime_maxCutSOCPPadConstraint s).comp ((hn.comp (fst _ _)).prod (snd _ _))
  have hcons := (listAppend _).comp (hmainCons.prod hpadCons)
  have hgraph : ComputableInPolyTime (fun I : SimpleMaxCutInstance ↦ I.graph)
      encI Cslib.Complexity.encGraph := by fun_prop
  have hbound : ComputableInPolyTime (fun I : SimpleMaxCutInstance ↦ I.bound)
      encI encNat := by fun_prop
  have heqRows := (computableInPolyTime_maxCutLiftEqRows s).comp hgraph
  have heqRhs := (computableInPolyTime_maxCutLiftEqRhs s).comp hgraph
  have hthr := rat_neg' (rat_natCast.comp hbound)
  exact encRatRankSOCPInstance_mk_polyTime hN hobj hcons heqRows heqRhs hthr

end PolyTime

/-- Shared evaluation lemma for `maxCutLiftEqRows` / `maxCutLiftEqRhs` on `(x, X, t, y)`. -/
theorem maxCutLiftEq_iff (G : Cslib.Complexity.Graph) (s : ℕ)
    (z : Fin (G.distinctVertices.length + G.distinctVertices.length * G.distinctVertices.length +
      1 + s) → ℝ) :
    let n := G.distinctVertices.length
    let N := n + n * n + 1 + s
    let zM : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r c ↦ z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩
    let zT : ℝ := z ⟨n + n * n, by dsimp only [n]; omega⟩
    let zY : Fin s → ℝ := fun p ↦ z ⟨n + n * n + 1 + p.1, by dsimp only [n]; omega⟩
    let w := graphWeightMatrix (simpleGraphOfCslibGraph G)
    (realRectMatOfList (maxCutLiftEqRows G s).length N (maxCutLiftEqRows G s) *ᵥ z =
      realVecOfList (maxCutLiftEqRows G s).length (maxCutLiftEqRhs G s)) ↔
    (zM.IsSymm ∧ (∀ i : Fin n, zM i i = 1) ∧ (maxCutSDPWeight w * zM).trace = zT ∧
      (∀ p : Fin s, zY p = 1)) := by
  classical
  dsimp only
  let n := G.distinctVertices.length
  let N := n + n * n + 1 + s
  let zM : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c ↦ z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩
  let zT : ℝ := z ⟨n + n * n, by dsimp only [n]; omega⟩
  let zY : Fin s → ℝ := fun p ↦ z ⟨n + n * n + 1 + p.1, by dsimp only [n]; omega⟩
  set G' := simpleGraphOfCslibGraph G
  set w := graphWeightMatrix G'
  have hw : w.IsSymm := isSymm_graphWeightMatrix G'
  set symRows := (List.range n).flatMap fun r ↦
    ((List.range n).filter fun c ↦ decide (r < c)).map fun c ↦
      (List.range N).map fun idx ↦
        if decide (idx = n + r * n + c) then (1 : ℚ)
        else if decide (idx = n + c * n + r) then (-1 : ℚ) else 0
  set diagRows := (List.range n).map fun i ↦
    (List.range N).map fun idx ↦ if decide (idx = n + i * n + i) then (1 : ℚ) else 0
  set objEqRow := (List.range N).map fun idx ↦
    if decide (n ≤ idx) && decide (idx < n + n * n) then
      let i := (idx - n) / n
      let j := (idx - n) % n
      if decide (i = j) then
        let deg : ℕ := (List.range n).countP fun q ↦
          !decide (q = i) && simpleMaxCutAdjBool G i q
        Neg.neg ((deg : ℚ) / 4)
      else if simpleMaxCutAdjBool G i j then (1 / 4 : ℚ) else 0
    else if decide (idx = n + n * n) then (-1 : ℚ) else 0
  set padEqRows := (List.range s).map fun p ↦
    (List.range N).map fun idx ↦ if decide (idx = n + n * n + 1 + p) then (1 : ℚ) else 0
  have hsymLen : symRows.length = ((List.range n).flatMap fun r ↦
      ((List.range n).filter fun c ↦ decide (r < c)).map fun c ↦ (r, c)).length := by
    simp only [symRows, List.length_flatMap, List.length_map]
  have hdot_sym : ∀ (r c : Fin n), r.1 < c.1 →
      realVecOfList N ((List.range N).map fun idx ↦
        if decide (idx = n + r.1 * n + c.1) then (1 : ℚ)
        else if decide (idx = n + c.1 * n + r.1) then (-1 : ℚ) else 0) ⬝ᵥ z =
      zM r c - zM c r := by
    intro r c hrc
    have hne_idx : n + r.1 * n + c.1 ≠ n + c.1 * n + r.1 := by
      intro heq
      have h1 : r.1 * n + c.1 = c.1 * n + r.1 := by omega
      have hdiv1 : (n * r.1 + c.1) / n = r.1 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.2, add_zero]
      have hdiv2 : (n * c.1 + r.1) / n = c.1 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.2, add_zero]
      have : r.1 = c.1 := by
        rw [Nat.mul_comm r.1 n, Nat.mul_comm c.1 n] at h1
        exact hdiv1.symm.trans ((congrArg (· / n) h1).trans hdiv2)
      omega
    let idx1 : Fin N := ⟨n + r.1 * n + c.1, by
      have := r.2; have := c.2; change _ < n + n * n + 1 + s; nlinarith⟩
    let idx2 : Fin N := ⟨n + c.1 * n + r.1, by
      have := r.2; have := c.2; change _ < n + n * n + 1 + s; nlinarith⟩
    have hne_fin : idx1 ≠ idx2 := fun h ↦ hne_idx (congrArg Fin.val h)
    simp only [dotProduct, realVecOfList]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_fin.symm, Finset.mem_univ idx2⟩)]
    have hrest : ∑ idx ∈ (Finset.univ.erase idx1).erase idx2,
        (((List.range N).map fun idx ↦
          if decide (idx = n + r.1 * n + c.1) then (1 : ℚ)
          else if decide (idx = n + c.1 * n + r.1) then (-1 : ℚ) else 0).getD idx.1 0 : ℝ) *
          z idx = 0 :=
      Finset.sum_eq_zero fun idx hidx ↦ by
        have hv1 : idx.1 ≠ n + r.1 * n + c.1 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1 (Fin.ext h)
        have hv2 : idx.1 ≠ n + c.1 * n + r.1 := fun h ↦
          (Finset.mem_erase.mp hidx).1 (Fin.ext h)
        rw [List.getD_eq_getElem _ _ (by simp [idx.2])]; simp [hv1, hv2]
    rw [hrest, add_zero, List.getD_eq_getElem _ _ (by simp [idx1.2]),
      List.getD_eq_getElem _ _ (by simp [idx2.2])]
    simp only [idx1, idx2, zM, Matrix.of_apply, List.getElem_map, List.getElem_range,
      decide_true, ↓reduceIte, Rat.cast_one, one_mul]
    have hne_idx' : ¬ n + c.1 * n + r.1 = n + r.1 * n + c.1 := Ne.symm hne_idx
    simp only [hne_idx', decide_false, Bool.false_eq_true, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
    ring
  have hdot_diag : ∀ i : Fin n,
      realVecOfList N ((List.range N).map fun idx ↦
        if decide (idx = n + i.1 * n + i.1) then (1 : ℚ) else 0) ⬝ᵥ z = zM i i := by
    intro i
    let idxi : Fin N := ⟨n + i.1 * n + i.1, by
      have := i.2; change _ < n + n * n + 1 + s; nlinarith⟩
    simp only [dotProduct, realVecOfList]
    rw [Finset.sum_eq_single idxi]
    · rw [List.getD_eq_getElem _ _ (by simp [idxi.2])]; simp [idxi, zM]
    · intro idx _ hne
      have hv : idx.1 ≠ n + i.1 * n + i.1 := fun h ↦ hne (Fin.ext h)
      rw [List.getD_eq_getElem _ _ (by simp [idx.2])]; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot_pad : ∀ p : Fin s,
      realVecOfList N ((List.range N).map fun idx ↦
        if decide (idx = n + n * n + 1 + p.1) then (1 : ℚ) else 0) ⬝ᵥ z = zY p := by
    intro p
    let idxp : Fin N := ⟨n + n * n + 1 + p.1, by omega⟩
    simp only [dotProduct, realVecOfList]
    rw [Finset.sum_eq_single idxp]
    · rw [List.getD_eq_getElem _ _ (by simp [idxp.2])]; simp [idxp, zY]
    · intro idx _ hne
      have hv : idx.1 ≠ n + n * n + 1 + p.1 := fun h ↦ hne (Fin.ext h)
      rw [List.getD_eq_getElem _ _ (by simp [idx.2])]; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot_objEq : realVecOfList N objEqRow ⬝ᵥ z = (maxCutSDPWeight w * zM).trace - zT := by
    have hsplit :
        realVecOfList N objEqRow ⬝ᵥ z =
        (∑ idx : Fin N,
          (if n ≤ idx.1 ∧ idx.1 < n + n * n then
            let i := (idx.1 - n) / n
            let j := (idx.1 - n) % n
            if i = j then
              -((((List.range n).countP fun q ↦
                !decide (q = i) && simpleMaxCutAdjBool G i q : ℕ) : ℝ) / 4)
            else if simpleMaxCutAdjBool G i j then (1 / 4 : ℝ) else 0
          else 0) * z idx) - zT := by
      have hsub_sum :
          realVecOfList N objEqRow ⬝ᵥ z + zT =
          ∑ idx : Fin N,
            (if n ≤ idx.1 ∧ idx.1 < n + n * n then
              let i := (idx.1 - n) / n
              let j := (idx.1 - n) % n
              if i = j then
                -((((List.range n).countP fun q ↦
                  !decide (q = i) && simpleMaxCutAdjBool G i q : ℕ) : ℝ) / 4)
              else if simpleMaxCutAdjBool G i j then (1 / 4 : ℝ) else 0
            else 0) * z idx := by
        have hzt : zT = ∑ idx : Fin N, (if idx.1 = n + n * n then (1 : ℝ) else 0) * z idx := by
          rw [Finset.sum_eq_single ⟨n + n * n, by omega⟩]
          · simp [zT]
          · intro idx _ hne; simp [show idx.1 ≠ n + n * n from fun h ↦ hne (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hzt, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        simp only [realVecOfList, objEqRow]
        rw [List.getD_eq_getElem _ _ (by simp [idx.2]), List.getElem_map, List.getElem_range]
        by_cases h1 : n ≤ idx.1 <;> by_cases h2 : idx.1 < n + n * n <;>
          by_cases h3 : idx.1 = n + n * n
        · omega
        · simp only [h1, h2, h3, decide_true, Bool.true_and, ↓reduceIte, zero_mul, add_zero]
          by_cases hij : (idx.1 - n) / n = (idx.1 - n) % n
          · simp [hij]
          · cases simpleMaxCutAdjBool G ((idx.1 - n) / n) ((idx.1 - n) % n) <;> simp [hij]
        · simp [h3]
        · simp [h1, h2, h3]
        · omega
        · simp [h1, h2, h3]
        · simp [h3]
        · simp [h1, h2, h3]
      linarith
    rw [hsplit, sum_fin_matrix_block (g := fun i j ↦
      if i = j then
        -((((List.range n).countP fun q ↦
          !decide (q = i) && simpleMaxCutAdjBool G i q : ℕ) : ℝ) / 4)
      else if simpleMaxCutAdjBool G i j then (1 / 4 : ℝ) else 0)]
    have htr : (maxCutSDPWeight w * zM).trace =
        ∑ r : Fin n, ∑ c : Fin n,
          (if r.1 = c.1 then
            -((((List.range n).countP fun q ↦
              !decide (q = r.1) && simpleMaxCutAdjBool G r.1 q : ℕ) : ℝ) / 4)
          else if simpleMaxCutAdjBool G r.1 c.1 then (1 / 4 : ℝ) else 0) *
            z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zM, Matrix.of_apply]
      rw [Finset.sum_comm]
      have hsym_W := isSymm_maxCutSDPWeight hw
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hsym_W.apply r c]
      congr 1
      simp only [maxCutSDPWeight_apply, w, graphWeightMatrix_apply]
      by_cases hrc : r = c
      · subst hrc; simp only [↓reduceIte]
        have hdeg :
            ((List.range n).countP (fun q ↦ !decide (q = r.1) && simpleMaxCutAdjBool G r.1 q) : ℝ) =
            ∑ q : Fin n, if q = r then 0 else if G'.Adj r q then 1 else 0 := by
          rw [List.countP_eq_length_filter]
          have hsum :
              (∑ q : Fin n, if q = r then (0 : ℝ) else if G'.Adj r q then 1 else 0) =
              ((Finset.univ.filter fun q : Fin n ↦ q ≠ r ∧ G'.Adj r q).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hqr : q = r <;> by_cases hadj : G'.Adj r q <;> simp [hqr, hadj]
          rw [hsum]; norm_cast
          rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
          refine Finset.card_bij (fun q hq ↦ ⟨q, by
            rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hq; exact hq.1⟩) ?_ ?_ ?_
          · intro q hq
            rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hq
            rw [Finset.mem_filter]
            have hq' := Bool.and_eq_true_iff.mp hq.2
            refine ⟨Finset.mem_univ _, fun hqr ↦ by
              have hne : q ≠ r.1 := by simpa using hq'.1
              exact hne (congrArg Fin.val hqr), ?_⟩
            have hdec := simpleMaxCutAdjBool_eq_decide G r ⟨q, hq.1⟩
            exact of_decide_eq_true (hdec.symm.trans hq'.2)
          · intro q₁ _ q₂ _ h; exact congrArg Fin.val h
          · intro q hq
            rw [Finset.mem_filter] at hq
            refine ⟨q.1, ?_, rfl⟩
            rw [List.mem_toFinset, List.mem_filter, List.mem_range]
            have hne : q.1 ≠ r.1 := fun h ↦ hq.2.1 (Fin.ext h)
            have hdec := simpleMaxCutAdjBool_eq_decide G r q
            exact ⟨q.2, by simp [hne, hdec, G', hq.2.2]⟩
        rw [hdeg]; ring
      · have hv : r.1 ≠ c.1 := fun h ↦ hrc (Fin.ext h)
        simp only [hrc, hv, ↓reduceIte, simpleMaxCutAdjBool_eq_decide G r c]
        by_cases hadj : (simpleGraphOfCslibGraph G).Adj r c <;> simp [G', hadj]
    rw [htr]
  have heq_len : (maxCutLiftEqRhs G s).length = (maxCutLiftEqRows G s).length := by
    simp [maxCutLiftEqRows, maxCutLiftEqRhs]
  have hzip_iff :
      (realRectMatOfList (maxCutLiftEqRows G s).length N (maxCutLiftEqRows G s) *ᵥ z =
        realVecOfList (maxCutLiftEqRows G s).length (maxCutLiftEqRhs G s)) ↔
      ∀ pair ∈ (maxCutLiftEqRows G s).zip (maxCutLiftEqRhs G s),
        realVecOfList N pair.1 ⬝ᵥ z = (pair.2 : ℝ) := by
    have hrow_iff :
        (realRectMatOfList (maxCutLiftEqRows G s).length N (maxCutLiftEqRows G s) *ᵥ z =
          realVecOfList (maxCutLiftEqRows G s).length (maxCutLiftEqRhs G s)) ↔
        ∀ idx : Fin (maxCutLiftEqRows G s).length,
          realVecOfList N ((maxCutLiftEqRows G s)[idx.1]) ⬝ᵥ z =
            ((maxCutLiftEqRhs G s)[idx.1]'(by rw [heq_len]; exact idx.2) : ℝ) := by
      constructor
      · intro h idx
        have hidx := congrFun h idx
        dsimp only [Matrix.mulVec, dotProduct, realRectMatOfList, realVecOfList,
          Matrix.of_apply] at hidx ⊢
        rw [List.getD_eq_getElem _ _ idx.2,
          List.getD_eq_getElem _ _ (by rw [heq_len]; exact idx.2)] at hidx
        exact hidx
      · intro h; ext idx
        have hidx := h idx
        dsimp only [Matrix.mulVec, dotProduct, realRectMatOfList, realVecOfList,
          Matrix.of_apply] at hidx ⊢
        rw [List.getD_eq_getElem _ _ idx.2,
          List.getD_eq_getElem _ _ (by rw [heq_len]; exact idx.2)]
        exact hidx
    rw [hrow_iff]
    constructor
    · intro h pair hpair
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hpair
      rw [List.length_zip, heq_len, Nat.min_self] at hi
      rw [← heq, List.getElem_zip]; exact h ⟨i, hi⟩
    · intro h idx
      have hmem : ((maxCutLiftEqRows G s)[idx.1],
          (maxCutLiftEqRhs G s)[idx.1]'(by rw [heq_len]; exact idx.2)) ∈
          (maxCutLiftEqRows G s).zip (maxCutLiftEqRhs G s) := by
        rw [List.mem_iff_getElem]
        refine ⟨idx.1, by rw [List.length_zip, heq_len, Nat.min_self]; exact idx.2, ?_⟩
        rw [List.getElem_zip]
      exact h ((maxCutLiftEqRows G s)[idx.1],
        (maxCutLiftEqRhs G s)[idx.1]'(by rw [heq_len]; exact idx.2)) hmem
  rw [hzip_iff]
  have hzip_eq : (maxCutLiftEqRows G s).zip (maxCutLiftEqRhs G s) =
      (symRows.zip (List.replicate symRows.length (0 : ℚ))) ++
      (diagRows.zip (List.replicate n (1 : ℚ))) ++
      [(objEqRow, (0 : ℚ))] ++
      (padEqRows.zip (List.replicate s (1 : ℚ))) := by
    dsimp only [maxCutLiftEqRows, maxCutLiftEqRhs]
    change (symRows ++ diagRows ++ [objEqRow] ++ padEqRows).zip
      (List.replicate ((List.range n).flatMap _).length (0 : ℚ) ++ List.replicate n (1 : ℚ) ++
        [(0 : ℚ)] ++ List.replicate s (1 : ℚ)) = _
    rw [← hsymLen]
    rw [List.zip_append (by simp [List.length_append, List.length_replicate, diagRows]),
      List.zip_append (by simp [List.length_append, List.length_replicate, diagRows]),
      List.zip_append (by simp)]
    simp
  rw [hzip_eq]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext r c
      rw [Matrix.transpose_apply]
      rcases lt_trichotomy r.1 c.1 with hlt | heq | hgt
      · have hrow_m : ((List.range N).map fun idx ↦
            if decide (idx = n + r.1 * n + c.1) then (1 : ℚ)
            else if decide (idx = n + c.1 * n + r.1) then (-1 : ℚ) else 0) ∈ symRows := by
          refine List.mem_flatMap.mpr ⟨r.1, List.mem_range.mpr r.2, ?_⟩
          refine List.mem_map.mpr ⟨c.1, ?_, rfl⟩
          rw [List.mem_filter, List.mem_range]; exact ⟨c.2, decide_eq_true hlt⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hrow_m
        have hmem : (symRows[idx], (0 : ℚ)) ∈ symRows.zip (List.replicate symRows.length 0) := by
          rw [List.mem_iff_getElem]; refine ⟨idx, by simp [hidx], ?_⟩
          rw [List.getElem_zip, List.getElem_replicate]
        have h0 := hall _ (Or.inl (Or.inl (Or.inl hmem)))
        rw [hget, hdot_sym r c hlt] at h0; push_cast at h0; linarith
      · obtain rfl : r = c := Fin.ext heq; rfl
      · have hrow_m : ((List.range N).map fun idx ↦
            if decide (idx = n + c.1 * n + r.1) then (1 : ℚ)
            else if decide (idx = n + r.1 * n + c.1) then (-1 : ℚ) else 0) ∈ symRows := by
          refine List.mem_flatMap.mpr ⟨c.1, List.mem_range.mpr c.2, ?_⟩
          refine List.mem_map.mpr ⟨r.1, ?_, rfl⟩
          rw [List.mem_filter, List.mem_range]; exact ⟨r.2, decide_eq_true hgt⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hrow_m
        have hmem : (symRows[idx], (0 : ℚ)) ∈ symRows.zip (List.replicate symRows.length 0) := by
          rw [List.mem_iff_getElem]; refine ⟨idx, by simp [hidx], ?_⟩
          rw [List.getElem_zip, List.getElem_replicate]
        have h0 := hall _ (Or.inl (Or.inl (Or.inl hmem)))
        rw [hget, hdot_sym c r hgt] at h0; push_cast at h0; linarith
    · intro i
      have hmem : ((List.range N).map fun idx ↦
          if decide (idx = n + i.1 * n + i.1) then (1 : ℚ) else 0, (1 : ℚ)) ∈
          diagRows.zip (List.replicate n (1 : ℚ)) := by
        rw [List.mem_iff_getElem]; refine ⟨i.1, by simp [diagRows, n], ?_⟩
        rw [List.getElem_zip, List.getElem_replicate]; simp [diagRows]
      have h1 := hall _ (Or.inl (Or.inl (Or.inr hmem)))
      rw [hdot_diag i] at h1; simpa [zM] using h1
    · have h0 := hall _ (Or.inl (Or.inr rfl))
      rw [hdot_objEq] at h0; push_cast at h0; linarith
    · intro p
      have hmem : ((List.range N).map fun idx ↦
          if decide (idx = n + n * n + 1 + p.1) then (1 : ℚ) else 0, (1 : ℚ)) ∈
          padEqRows.zip (List.replicate s (1 : ℚ)) := by
        rw [List.mem_iff_getElem]; refine ⟨p.1, by simp [padEqRows, p.2], ?_⟩
        rw [List.getElem_zip, List.getElem_replicate]; simp [padEqRows]
      have h1 := hall _ (Or.inr hmem)
      rw [hdot_pad p] at h1; simpa using h1
  · rintro ⟨hsym, hdiag, htr, hpad⟩ pair hpair
    rcases hpair with ((hs | hd) | hobj_m) | hp
    · rw [List.mem_iff_getElem] at hs
      obtain ⟨idx, hidx, rfl⟩ := hs
      rw [List.getElem_zip, List.getElem_replicate]
      have hrow_m : symRows[idx]'(by simpa using hidx) ∈ symRows := List.getElem_mem _
      rcases List.mem_flatMap.mp hrow_m with ⟨r, hr, hrc⟩
      rcases List.mem_map.mp hrc with ⟨c, hc, hrc_eq⟩
      rw [List.mem_range] at hr; rw [List.mem_filter, List.mem_range] at hc
      rw [← hrc_eq, hdot_sym ⟨r, hr⟩ ⟨c, hc.1⟩ (of_decide_eq_true hc.2)]
      have hrc_sym : zM ⟨c, hc.1⟩ ⟨r, hr⟩ = zM ⟨r, hr⟩ ⟨c, hc.1⟩ :=
        congrFun (congrFun hsym ⟨r, hr⟩) ⟨c, hc.1⟩
      simp [hrc_sym]
    · rw [List.mem_iff_getElem] at hd
      obtain ⟨idx, hidx, rfl⟩ := hd
      have hidx' : idx < n := by simpa [diagRows] using hidx
      rw [List.getElem_zip, List.getElem_replicate]
      simp only [diagRows, List.getElem_map, List.getElem_range]
      rw [hdot_diag ⟨idx, hidx'⟩]; simpa [zM] using hdiag ⟨idx, hidx'⟩
    · rw [hobj_m, hdot_objEq, htr]; simp [zT, n]
    · rw [List.mem_iff_getElem] at hp
      obtain ⟨idx, hidx, rfl⟩ := hp
      have hidx' : idx < s := by simpa [padEqRows] using hidx
      rw [List.getElem_zip, List.getElem_replicate]
      simp only [padEqRows, List.getElem_map, List.getElem_range]
      rw [hdot_pad ⟨idx, hidx'⟩]; simpa [zY] using hpad ⟨idx, hidx'⟩

private theorem maxCutSOCPMainConstraint_dot_cVec (n s : ℕ)
    (ℓ : Fin (1 + n * (n + 1) / 2)) (z : Fin (n + n * n + 1 + s) → ℝ) :
    realVecOfList (n + n * n + 1 + s) (maxCutSOCPMainConstraint n s ℓ.1).cVec ⬝ᵥ z =
      (canonicalPSDBasis n ℓ * Matrix.of fun (r c : Fin n) ↦
        z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩).trace := by
  let N := n + n * n + 1 + s
  have hterm :
      realVecOfList N (maxCutSOCPMainConstraint n s ℓ.1).cVec ⬝ᵥ z =
      ∑ idx : Fin N,
        (if n ≤ idx.1 ∧ idx.1 < n + n * n then
          (canonicalPSDBasisRat n ℓ.1 ((idx.1 - n) / n) ((idx.1 - n) % n) : ℝ)
        else 0) * z idx := by
    simp only [realVecOfList, maxCutSOCPMainConstraint, dotProduct]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact idx.2),
      List.getElem_map, List.getElem_range]
    by_cases h1 : n ≤ idx.1 <;> by_cases h2 : idx.1 < n + n * n <;> simp [h1, h2]
  rw [hterm, sum_fin_matrix_block (g := fun a b ↦ (canonicalPSDBasisRat n ℓ.1 a b : ℝ))]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  have hsym := isSymm_canonicalPSDBasis n ℓ
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [canonicalPSDBasisRat_eq n ℓ c r, hsym.apply r c]

private theorem maxCutSOCPMainConstraint_lhs (n s : ℕ)
    (ℓ : Fin (1 + n * (n + 1) / 2)) (z : Fin (n + n * n + 1 + s) → ℝ) :
    socpLhsNorm
      (realRectMatOfList (maxCutSOCPMainConstraint n s ℓ.1).rows.length (n + n * n + 1 + s)
        (maxCutSOCPMainConstraint n s ℓ.1).rows)
      (realVecOfList (maxCutSOCPMainConstraint n s ℓ.1).rows.length
        (maxCutSOCPMainConstraint n s ℓ.1).rhsVec) z =
    ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ)
      ((canonicalPSDBasis n ℓ * Matrix.of fun (r c : Fin n) ↦
        z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩).trace - 1)
      (fun j : Fin n ↦
        2 * (((canonicalPSDFactor n ℓ).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ
          fun i : Fin n ↦ z ⟨i.1, by omega⟩) j))‖ := by
  let N := n + n * n + 1 + s
  have hlen : (maxCutSOCPMainConstraint n s ℓ.1).rows.length = n + 1 := by
    simp [maxCutSOCPMainConstraint]
  rw [socpLhsNorm_def]
  have hnorm_sq : ∀ (u : Fin (maxCutSOCPMainConstraint n s ℓ.1).rows.length → ℝ)
      (v : Fin (n + 1) → ℝ),
      (∀ i : Fin (n + 1), u ⟨i.1, by rw [hlen]; exact i.2⟩ = v i) →
      ‖WithLp.toLp 2 u‖ = ‖WithLp.toLp 2 v‖ := by
    intro u v huv
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by have := i.2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h)
      · intro i _; exact ⟨⟨i.1, by rw [hlen]; exact i.2⟩, Finset.mem_univ _, rfl⟩
      · intro i _; simp [huv ⟨i.1, by have := i.2; omega⟩]
    have h1 : 0 ≤ ‖WithLp.toLp 2 u‖ := norm_nonneg _
    have h2 : 0 ≤ ‖WithLp.toLp 2 v‖ := norm_nonneg _
    nlinarith
  apply hnorm_sq
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.cons_zero, Fin.val_zero]
    have hrow0_eq :
        (∑ j : Fin N, realRectMatOfList (maxCutSOCPMainConstraint n s ℓ.1).rows.length N
            (maxCutSOCPMainConstraint n s ℓ.1).rows
            ⟨0, by rw [hlen]; exact Nat.zero_lt_succ n⟩ j * z j) =
        (canonicalPSDBasis n ℓ * Matrix.of fun (r c : Fin n) ↦
          z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩).trace := by
      rw [← maxCutSOCPMainConstraint_dot_cVec n s ℓ z]
      refine Finset.sum_congr rfl fun j _ ↦ rfl
    have hrhs0 : realVecOfList (maxCutSOCPMainConstraint n s ℓ.1).rows.length
        (maxCutSOCPMainConstraint n s ℓ.1).rhsVec
        ⟨0, by rw [hlen]; exact Nat.zero_lt_succ n⟩ = -1 := by
      simp [realVecOfList, maxCutSOCPMainConstraint]
    rw [hrow0_eq, hrhs0]; ring
  | succ j =>
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.cons_succ, Fin.val_succ]
    have hrhsj : realVecOfList (maxCutSOCPMainConstraint n s ℓ.1).rows.length
        (maxCutSOCPMainConstraint n s ℓ.1).rhsVec
        ⟨j.1 + 1, by rw [hlen]; omega⟩ = 0 := by
      simp only [realVecOfList, maxCutSOCPMainConstraint, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp [j.2])]; simp
    rw [hrhsj, add_zero]
    have hrowj :
        (∑ idx : Fin N, realRectMatOfList (maxCutSOCPMainConstraint n s ℓ.1).rows.length N
            (maxCutSOCPMainConstraint n s ℓ.1).rows
            ⟨j.1 + 1, by rw [hlen]; omega⟩ idx * z idx) =
        ∑ idx : Fin N,
          (if idx.1 < n then
            if canonicalPSDFactorBit n ℓ.1 idx.1 j.1 then (2 : ℝ) else 0
          else 0) * z idx := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [realRectMatOfList, Matrix.of_apply, maxCutSOCPMainConstraint]
      rw [List.getD_cons_succ, List.getD_eq_getElem (n := j.1) _ _ (by simp [j.2]),
        List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact idx.2),
        List.getElem_map, List.getElem_range]
      by_cases hlt : idx.1 < n <;>
        cases canonicalPSDFactorBit n ℓ.1 idx.1 j.1 <;> simp [hlt]
    rw [hrowj, sum_fin_vec_block
      (g := fun r ↦ if canonicalPSDFactorBit n ℓ.1 r j.1 then (2 : ℝ) else 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.map_apply, canonicalPSDFactor_apply]
    cases canonicalPSDFactorBit n ℓ.1 r.1 j.1 <;> simp

private theorem maxCutSOCPPadConstraint_lhs (n s : ℕ) (p : Fin s)
    (z : Fin (n + n * n + 1 + s) → ℝ) :
    socpLhsNorm
      (realRectMatOfList (maxCutSOCPPadConstraint n s p.1).rows.length (n + n * n + 1 + s)
        (maxCutSOCPPadConstraint n s p.1).rows)
      (realVecOfList (maxCutSOCPPadConstraint n s p.1).rows.length
        (maxCutSOCPPadConstraint n s p.1).rhsVec) z = |z ⟨n + n * n + 1 + p.1, by omega⟩| := by
  let N := n + n * n + 1 + s
  rw [socpLhsNorm_def]
  have hsq :
      ‖WithLp.toLp 2 (realRectMatOfList 1 N (maxCutSOCPPadConstraint n s p.1).rows *ᵥ z +
        realVecOfList 1 (maxCutSOCPPadConstraint n s p.1).rhsVec)‖ ^ 2 =
        (z ⟨n + n * n + 1 + p.1, by omega⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; congr 1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, realVecOfList, realRectMatOfList,
      Matrix.of_apply, maxCutSOCPPadConstraint, Fin.val_zero, List.getD_cons_zero,
      Rat.cast_zero, add_zero]
    rw [Finset.sum_eq_single ⟨n + n * n + 1 + p.1, by omega⟩]
    · rw [List.getD_eq_getElem _ _
        (by rw [List.length_map, List.length_range]; dsimp only [N]; omega)]
      simp
    · intro idx _ hne
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact idx.2)]
      simp [show idx.1 ≠ n + n * n + 1 + p.1 from fun h ↦ hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnn : 0 ≤ ‖WithLp.toLp 2
      (realRectMatOfList 1 N (maxCutSOCPPadConstraint n s p.1).rows *ᵥ z +
        realVecOfList 1 (maxCutSOCPPadConstraint n s p.1).rhsVec)‖ := norm_nonneg _
  have habs : 0 ≤ |z ⟨n + n * n + 1 + p.1, by omega⟩| := abs_nonneg _
  rw [← sq_abs (z ⟨n + n * n + 1 + p.1, by omega⟩)] at hsq
  change ‖WithLp.toLp 2 (realRectMatOfList 1 N (maxCutSOCPPadConstraint n s p.1).rows *ᵥ z +
    realVecOfList 1 (maxCutSOCPPadConstraint n s p.1).rhsVec)‖ = _
  nlinarith

private theorem maxCutSOCPPadConstraint_rhs (n s : ℕ) (p : Fin s)
    (z : Fin (n + n * n + 1 + s) → ℝ) :
    realVecOfList (n + n * n + 1 + s) (maxCutSOCPPadConstraint n s p.1).cVec ⬝ᵥ z +
      ((maxCutSOCPPadConstraint n s p.1).dVal : ℝ) = 2 := by
  have hzero : realVecOfList (n + n * n + 1 + s) (maxCutSOCPPadConstraint n s p.1).cVec ⬝ᵥ z =
      0 := by
    simp only [dotProduct, realVecOfList, maxCutSOCPPadConstraint]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact idx.2)]; simp
  rw [hzero, zero_add]; simp [maxCutSOCPPadConstraint]

/-- **Theorem 4.2 (`socp:rank:hardness`)**: for every constant `s ≥ 0`, rank-constrained SOCP
with rank constraint `rank(x) ≤ k + s` (`ratRankSOCPLanguage s`) is $\mathrm{NP}$-hard. -/
theorem rankSOCP_npHard (s : ℕ) :
    Cslib.Complexity.NPHard encRatRankSOCPInstance (ratRankSOCPLanguage s) := by
  refine simpleMaxCut_npComplete.2.trans ⟨simpleMaxCutToRankSOCP s,
    computableInPolyTime_simpleMaxCutToRankSOCP s, fun I ↦ ?_⟩
  let n := I.graph.distinctVertices.length
  let k := 1 + n * (n + 1) / 2
  let N := n + n * n + 1 + s
  set G := simpleGraphOfCslibGraph I.graph
  set w := graphWeightMatrix G
  have hw : w.IsSymm := isSymm_graphWeightMatrix G
  set inst := simpleMaxCutToRankSOCP s I
  have hinst_len : inst.socpCons.length = k + s := by simp [inst, simpleMaxCutToRankSOCP, k, n]
  let zX : (Fin N → ℝ) → (Fin n → ℝ) := fun z i ↦ z ⟨i.1, by dsimp only [N]; omega⟩
  let zM : (Fin N → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun z ↦
    Matrix.of fun r c ↦ z ⟨n + r.1 * n + c.1, by change _ < n + n * n + 1 + s; nlinarith [r.2, c.2]⟩
  let zT : (Fin N → ℝ) → ℝ := fun z ↦ z ⟨n + n * n, by dsimp only [N]; omega⟩
  let zY : (Fin N → ℝ) → (Fin s → ℝ) := fun z p ↦ z ⟨n + n * n + 1 + p.1, by dsimp only [N]; omega⟩
  let pack : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ → (Fin s → ℝ) → (Fin N → ℝ) :=
    fun x M t y idx ↦
      if h1 : idx.1 < n then x ⟨idx.1, h1⟩
      else if h2 : idx.1 < n + n * n then
        have hsub : idx.1 - n < n * n := by omega
        have hn_pos : 0 < n := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0] at hsub; omega
        M ⟨(idx.1 - n) / n, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hsub)⟩
          ⟨(idx.1 - n) % n, Nat.mod_lt _ hn_pos⟩
      else if _h3 : idx.1 = n + n * n then t
      else y ⟨idx.1 - (n + n * n + 1), by have hlt : idx.1 < n + n * n + 1 + s := idx.2; omega⟩
  have hpack_X : ∀ x M t y, zX (pack x M t y) = x := fun x M t y ↦ by
    ext i; simp [zX, pack, i.2]
  have hpack_M : ∀ x M t y, zM (pack x M t y) = M := fun x M t y ↦ by
    ext r c
    have hn_pos : 0 < n := by have := r.2; omega
    have hlt : n + r.1 * n + c.1 < n + n * n := by have := r.2; have := c.2; nlinarith
    have hsub : n + r.1 * n + c.1 - n = n * r.1 + c.1 := by rw [Nat.mul_comm]; omega
    have hdiv : (n * r.1 + c.1) / n = r.1 := by
      rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : (n * r.1 + c.1) % n = c.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
    simp [zM, pack, show ¬ n + r.1 * n + c.1 < n by omega, hlt, hsub, hdiv, hmod]
  have hpack_T : ∀ x M t y, zT (pack x M t y) = t := fun x M t y ↦ by
    simp [zT, pack, show ¬ n + n * n < n by omega]
  have hpack_Y : ∀ x M t y, zY (pack x M t y) = y := fun x M t y ↦ by
    ext p
    simp [zY, pack, show ¬ n + n * n + 1 + p.1 < n by omega,
      show ¬ n + n * n + 1 + p.1 < n + n * n by omega,
      show n + n * n + 1 + p.1 ≠ n + n * n by omega]
  let Ai : ∀ i : Fin inst.socpCons.length,
      Matrix (Fin (inst.socpCons[i.1]).rows.length) (Fin N) ℝ :=
    fun i ↦ realRectMatOfList (inst.socpCons[i.1]).rows.length N (inst.socpCons[i.1]).rows
  let bi : ∀ i : Fin inst.socpCons.length, Fin (inst.socpCons[i.1]).rows.length → ℝ :=
    fun i ↦ realVecOfList (inst.socpCons[i.1]).rows.length (inst.socpCons[i.1]).rhsVec
  let ci : Fin inst.socpCons.length → Fin N → ℝ :=
    fun i ↦ realVecOfList N (inst.socpCons[i.1]).cVec
  let di : Fin inst.socpCons.length → ℝ := fun i ↦ ((inst.socpCons[i.1]).dVal : ℝ)
  have hobj_dot : ∀ z : Fin N → ℝ, realVecOfList N inst.obj ⬝ᵥ z = zT z := by
    intro z
    simp only [dotProduct, realVecOfList, inst, simpleMaxCutToRankSOCP]
    rw [Finset.sum_eq_single ⟨n + n * n, by dsimp only [n, N]; omega⟩]
    · rw [List.getD_eq_getElem _ _
        (by rw [List.length_map, List.length_range]; dsimp only [n, N]; omega)]
      simp [zT, n]
    · intro idx _ hne
      have hv : idx.1 ≠ n + n * n := fun h ↦ hne (Fin.ext h)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact idx.2)]
      simp [hv, n]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [mem_simpleMaxCut_iff_le_maxWeightedCut]
  constructor
  · intro hle
    obtain ⟨S, hS⟩ := exists_weightedCutVal_eq_maxWeightedCut w
    let x := signVecOfFinset S
    let X := Matrix.vecMulVec x x
    let t := (maxCutSDPWeight w * X).trace
    let z := pack x X t (fun _ ↦ 1)
    have hzx : zX z = x := hpack_X x X t (fun _ ↦ 1)
    have hzM : zM z = X := hpack_M x X t (fun _ ↦ 1)
    have hzT : zT z = t := hpack_T x X t (fun _ ↦ 1)
    have hzY : zY z = fun _ ↦ 1 := hpack_Y x X t (fun _ ↦ 1)
    refine ⟨z, ⟨⟨fun i ↦ ?_, (maxCutLiftEq_iff I.graph s z).mpr ?_⟩, ?_⟩, ?_⟩
    · dsimp only
      by_cases hi : i.1 < k
      · have hget : inst.socpCons[i.1] = maxCutSOCPMainConstraint n s i.1 := by
          simp only [inst, simpleMaxCutToRankSOCP]
          rw [List.getElem_append_left (by rw [List.length_map, List.length_range]; exact hi)]
          simp [n]
        have hstep : ∀ c : RatSOCPConstraint, c = maxCutSOCPMainConstraint n s i.1 →
            socpLhsNorm (realRectMatOfList c.rows.length N c.rows)
              (realVecOfList c.rows.length c.rhsVec) z ≤
            realVecOfList N c.cVec ⬝ᵥ z + (c.dVal : ℝ) := by
          rintro _ rfl
          rw [maxCutSOCPMainConstraint_lhs n s ⟨i.1, hi⟩ z,
            maxCutSOCPMainConstraint_dot_cVec n s ⟨i.1, hi⟩ z,
            show ((maxCutSOCPMainConstraint n s i.1).dVal : ℝ) = 1 by
              simp [maxCutSOCPMainConstraint]]
          dsimp only [zX, zM] at hzx hzM; rw [hzx, hzM]
          exact ((canonicalPSDBasis_socp_rank_le_iff (Matrix.transpose_vecMulVec x x) x).mpr rfl).1
            ⟨i.1, hi⟩
        exact hstep _ hget
      · have hp : i.1 - k < s := by rw [hinst_len] at i; omega
        have hget : inst.socpCons[i.1] = maxCutSOCPPadConstraint n s (i.1 - k) := by
          simp only [inst, simpleMaxCutToRankSOCP]
          rw [List.getElem_append_right (by
            rw [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]
          simp [k, n]
        have hstep : ∀ c : RatSOCPConstraint, c = maxCutSOCPPadConstraint n s (i.1 - k) →
            socpLhsNorm (realRectMatOfList c.rows.length N c.rows)
              (realVecOfList c.rows.length c.rhsVec) z ≤
            realVecOfList N c.cVec ⬝ᵥ z + (c.dVal : ℝ) := by
          rintro _ rfl
          rw [maxCutSOCPPadConstraint_lhs n s ⟨i.1 - k, hp⟩ z,
            maxCutSOCPPadConstraint_rhs n s ⟨i.1 - k, hp⟩ z]
          change |zY z ⟨i.1 - k, hp⟩| ≤ 2; rw [hzY]; norm_num
        exact hstep _ hget
    · dsimp only
      change (zM z).IsSymm ∧ (∀ i : Fin n, zM z i i = 1) ∧
        (maxCutSDPWeight w * zM z).trace = zT z ∧ ∀ p : Fin s, zY z p = 1
      rw [hzM, hzT, hzY]
      refine ⟨Matrix.transpose_vecMulVec x x, fun i ↦ ?_, rfl, fun _ ↦ rfl⟩
      have hsq := (isSignVec_iff_sq_eq_one (x := x)).mp (isSignVec_signVecOfFinset S) i
      simpa only [X, Matrix.vecMulVec_apply, ← sq] using hsq
    · have hmain_act : ∀ ℓ : Fin k,
          socpLhsNorm (Ai ⟨ℓ.1, by rw [hinst_len]; omega⟩) (bi ⟨ℓ.1, by rw [hinst_len]; omega⟩) z =
          ci ⟨ℓ.1, by rw [hinst_len]; omega⟩ ⬝ᵥ z + di ⟨ℓ.1, by rw [hinst_len]; omega⟩ := by
        intro ℓ
        have hget : inst.socpCons[ℓ.1]'(by rw [hinst_len]; omega) =
            maxCutSOCPMainConstraint n s ℓ.1 := by
          simp only [inst, simpleMaxCutToRankSOCP]
          rw [List.getElem_append_left (by simp [k, n])]; simp [n]
        have hstep : ∀ c : RatSOCPConstraint, c = maxCutSOCPMainConstraint n s ℓ.1 →
            socpLhsNorm (realRectMatOfList c.rows.length N c.rows)
              (realVecOfList c.rows.length c.rhsVec) z =
            realVecOfList N c.cVec ⬝ᵥ z + (c.dVal : ℝ) := by
          rintro _ rfl
          rw [maxCutSOCPMainConstraint_lhs n s ℓ z, maxCutSOCPMainConstraint_dot_cVec n s ℓ z,
            show ((maxCutSOCPMainConstraint n s ℓ.1).dVal : ℝ) = 1 by
              simp [maxCutSOCPMainConstraint],
            socp_eq_iff_a_eq_dotProduct_self]
          dsimp only [zX, zM] at hzx hzM; rw [hzx, hzM]
          dsimp only [X]; rw [canonicalPSDBasis_def]; dsimp only
          set V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
          symm
          rw [trace_mul_vecMulVec_self, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            Matrix.mulVec_mulVec, dotProduct_comm]
        exact hstep _ hget
      have hs_ge : k ≤ socpActiveCount Ai bi ci di z := by
        let f : Fin k ↪ Fin inst.socpCons.length :=
          ⟨fun ℓ ↦ ⟨ℓ.1, by rw [hinst_len]; omega⟩,
            fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin inst.socpCons.length → ℕ) h)⟩
        have hsub : Finset.univ.map f ⊆
            Finset.univ.filter fun i : Fin inst.socpCons.length ↦
              socpLhsNorm (Ai i) (bi i) z = ci i ⬝ᵥ z + di i := by
          intro i hi
          rcases Finset.mem_map.mp hi with ⟨ℓ, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmain_act ℓ⟩
        rw [socpActiveCount_apply]
        simpa using Finset.card_le_card hsub
      have hrank' : 2 * inst.socpCons.length - socpActiveCount Ai bi ci di z -
          socpZeroActiveCount Ai bi ci di z ≤ inst.socpCons.length + s := by omega
      exact hrank'
    · change realVecOfList N inst.obj ⬝ᵥ z ≤ (inst.threshold : ℝ)
      rw [hobj_dot, hzT]
      dsimp only [t, X, x]
      rw [trace_maxCutSDPWeight_vecMulVec_self hw (isSignVec_signVecOfFinset S),
        finsetOfSignVec_signVecOfFinset, hS]
      dsimp only [inst, simpleMaxCutToRankSOCP]
      push_cast; linarith
  · rintro ⟨z0, ⟨⟨hsocp, heq⟩, hrank⟩, hobj⟩
    let z : Fin N → ℝ := z0
    obtain ⟨hsym, hdiag, htr, hpad⟩ := (maxCutLiftEq_iff I.graph s z).mp heq
    have hpad_strict : ∀ p : Fin s,
        let i : Fin inst.socpCons.length := ⟨k + p.1, by rw [hinst_len]; omega⟩
        socpLhsNorm (Ai i) (bi i) z ≠ ci i ⬝ᵥ z + di i := by
      intro p
      have hget : inst.socpCons[k + p.1]'(by rw [hinst_len]; omega) =
          maxCutSOCPPadConstraint n s p.1 := by
        simp only [inst, simpleMaxCutToRankSOCP]
        rw [List.getElem_append_right (by simp [k, n])]; simp [k, n]
      have hstep : ∀ c : RatSOCPConstraint, c = maxCutSOCPPadConstraint n s p.1 →
          socpLhsNorm (realRectMatOfList c.rows.length N c.rows)
            (realVecOfList c.rows.length c.rhsVec) z ≠
          realVecOfList N c.cVec ⬝ᵥ z + (c.dVal : ℝ) := by
        rintro _ rfl
        rw [maxCutSOCPPadConstraint_lhs n s p z, maxCutSOCPPadConstraint_rhs n s p z]
        have hp1 : zY z p = 1 := hpad p
        change |zY z p| ≠ 2; rw [hp1]; norm_num
      exact hstep _ hget
    have hmain_not_zero : ∀ ℓ : Fin k,
        let i : Fin inst.socpCons.length := ⟨ℓ.1, by rw [hinst_len]; omega⟩
        ¬ (socpLhsNorm (Ai i) (bi i) z = 0 ∧ ci i ⬝ᵥ z + di i = 0) := by
      intro ℓ
      have hget : inst.socpCons[ℓ.1]'(by rw [hinst_len]; omega) =
          maxCutSOCPMainConstraint n s ℓ.1 := by
        simp only [inst, simpleMaxCutToRankSOCP]
        rw [List.getElem_append_left (by simp [k, n])]; simp [n]
      have hstep : ∀ c : RatSOCPConstraint, c = maxCutSOCPMainConstraint n s ℓ.1 →
          ¬ (socpLhsNorm (realRectMatOfList c.rows.length N c.rows)
              (realVecOfList c.rows.length c.rhsVec) z = 0 ∧
            realVecOfList N c.cVec ⬝ᵥ z + (c.dVal : ℝ) = 0) := by
        rintro _ rfl
        rw [maxCutSOCPMainConstraint_lhs n s ℓ z, maxCutSOCPMainConstraint_dot_cVec n s ℓ z]
        have hd : ((maxCutSOCPMainConstraint n s ℓ.1).dVal : ℝ) = 1 := by
          simp [maxCutSOCPMainConstraint]
        rw [hd]; exact socp_not_both_zero _ _
      exact hstep _ hget
    have he_zero : socpZeroActiveCount Ai bi ci di z = 0 := by
      rw [socpZeroActiveCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      by_cases hi : i.1 < k
      · exact hmain_not_zero ⟨i.1, hi⟩
      · have hp : i.1 - k < s := by have := i.2; omega
        intro hboth
        apply hpad_strict ⟨i.1 - k, hp⟩
        have hki : k + (i.1 - k) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hi)
        have heq_i : (⟨k + (i.1 - k), by rw [hki]; exact i.2⟩ : Fin inst.socpCons.length) = i :=
          Fin.ext hki
        rw [heq_i, hboth.1, hboth.2]
    have hcard_lt : (Finset.univ.filter (fun i : Fin inst.socpCons.length ↦ i.1 < k)).card = k := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin k)))
        (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_).trans (by simp)
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro ℓ _; exact ⟨⟨ℓ.1, by rw [hinst_len]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.2⟩, rfl⟩
    have hact_sub :
        (Finset.univ.filter fun i : Fin inst.socpCons.length ↦
          socpLhsNorm (Ai i) (bi i) z = ci i ⬝ᵥ z + di i) ⊆
        Finset.univ.filter (fun i : Fin inst.socpCons.length ↦ i.1 < k) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hp : i.1 - k < s := by have := i.2; omega
      apply hpad_strict ⟨i.1 - k, hp⟩
      have hki : k + (i.1 - k) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hge)
      have heq_i : (⟨k + (i.1 - k), by rw [hki]; exact i.2⟩ : Fin inst.socpCons.length) = i :=
        Fin.ext hki
      rw [heq_i]; exact hi.2
    have hs_eq_k : socpActiveCount Ai bi ci di z = k := by
      have hs_le : socpActiveCount Ai bi ci di z ≤ k := by
        rw [socpActiveCount_apply]; exact (Finset.card_le_card hact_sub).trans_eq hcard_lt
      have hrank' : 2 * inst.socpCons.length - socpActiveCount Ai bi ci di z -
          socpZeroActiveCount Ai bi ci di z ≤ inst.socpCons.length + s := hrank
      omega
    have hact_eq :
        (Finset.univ.filter fun i : Fin inst.socpCons.length ↦
          socpLhsNorm (Ai i) (bi i) z = ci i ⬝ᵥ z + di i) =
        Finset.univ.filter (fun i : Fin inst.socpCons.length ↦ i.1 < k) :=
      Finset.eq_of_subset_of_card_le hact_sub
        (by rw [hcard_lt, ← socpActiveCount_apply]; exact hs_eq_k.ge)
    have hM_eq : zM z = Matrix.vecMulVec (zX z) (zX z) := by
      have hiff := canonicalPSDBasis_socp_rank_le_iff hsym (zX z)
      dsimp only at hiff
      apply hiff.mp
      let lhs_fn : Fin k → ℝ := fun ℓ ↦
        ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) ((canonicalPSDBasis n ℓ * zM z).trace - 1)
          (fun j ↦ 2 * (((canonicalPSDFactor n ℓ).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ zX z) j))‖
      have hmain_eq_all : ∀ ℓ : Fin k, lhs_fn ℓ = (canonicalPSDBasis n ℓ * zM z).trace + 1 := by
        intro ℓ
        have hmem_ℓ : (⟨ℓ.1, by rw [hinst_len]; omega⟩ : Fin inst.socpCons.length) ∈
            Finset.univ.filter (fun i : Fin inst.socpCons.length ↦ i.1 < k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.2⟩
        rw [← hact_eq] at hmem_ℓ
        have hact_ℓ := (Finset.mem_filter.mp hmem_ℓ).2
        have hget : inst.socpCons[ℓ.1]'(by rw [hinst_len]; omega) =
            maxCutSOCPMainConstraint n s ℓ.1 := by
          simp only [inst, simpleMaxCutToRankSOCP]
          rw [List.getElem_append_left (by simp [k, n])]; simp [n]
        have hstep : ∀ c : RatSOCPConstraint, c = maxCutSOCPMainConstraint n s ℓ.1 →
            socpLhsNorm (realRectMatOfList c.rows.length N c.rows)
              (realVecOfList c.rows.length c.rhsVec) z =
            realVecOfList N c.cVec ⬝ᵥ z + (c.dVal : ℝ) →
            lhs_fn ℓ = (canonicalPSDBasis n ℓ * zM z).trace + 1 := by
          rintro _ rfl h
          rw [maxCutSOCPMainConstraint_lhs n s ℓ z, maxCutSOCPMainConstraint_dot_cVec n s ℓ z] at h
          simpa [lhs_fn, maxCutSOCPMainConstraint] using h
        exact hstep _ hget hact_ℓ
      refine ⟨fun ℓ ↦ le_of_eq (hmain_eq_all ℓ), ?_⟩
      have hcard_k : (Finset.univ.filter fun ℓ : Fin k ↦
          lhs_fn ℓ = (canonicalPSDBasis n ℓ * zM z).trace + 1).card = k := by
        have hsub : (Finset.univ.filter fun ℓ : Fin k ↦
            lhs_fn ℓ = (canonicalPSDBasis n ℓ * zM z).trace + 1) = Finset.univ := by
          ext ℓ; simp [hmain_eq_all ℓ]
        rw [hsub]; simp
      dsimp only [lhs_fn, k, n] at hcard_k ⊢; rw [hcard_k]; omega
    have hsign : IsSignVec (zX z) := (isSignVec_iff_sq_eq_one (x := zX z)).mpr fun i ↦ by
      have hi : zM z i i = 1 := hdiag i
      rw [hM_eq] at hi; simpa [Matrix.vecMulVec_apply, sq] using hi
    have hobj' : realVecOfList N inst.obj ⬝ᵥ z ≤ (inst.threshold : ℝ) := hobj
    have htr' : (maxCutSDPWeight w * zM z).trace = zT z := htr
    rw [hobj_dot z, ← htr', hM_eq, trace_maxCutSDPWeight_vecMulVec_self hw hsign] at hobj'
    have hcut := weightedCutVal_le_maxWeightedCut w (finsetOfSignVec (zX z))
    dsimp only [inst, simpleMaxCutToRankSOCP] at hobj'
    push_cast at hobj'; linarith

/-! ### Non-degenerate intended-domain witness -/

/-- Non-degenerate witness verifying `socpRank` agreement with `hpRank (lorentzProdPoly ms)` on a
genuine active boundary point in `ℝ²`. -/
theorem hyperbolicSOCP_nondegenerate_witness :
    let ms : Fin 1 → ℕ := fun _ ↦ 1
    let A : ∀ i : Fin 1, Matrix (Fin (ms i)) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ j ↦
      if j = 0 then 1 else 0
    let b : ∀ i : Fin 1, Fin (ms i) → ℝ := fun _ _ ↦ 0
    let c : Fin 1 → Fin 2 → ℝ := fun _ j ↦ if j = 1 then 1 else 0
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let x : Fin 2 → ℝ := ![1, 1]
    hpRank (lorentzProdPoly ms) (lorentzDir ms) (socpLorentzPoint A b c d x) = 1 ∧
      socpRank A b c d x = 1 := by
  intro ms A b c d x
  have hnorm : socpLhsNorm (A 0) (b 0) x = 1 := by
    have hv : A 0 *ᵥ x + b 0 = ![1] := by
      ext i; fin_cases i; change (∑ j : Fin 2, A 0 0 j * x j) + b 0 0 = 1
      rw [Fin.sum_univ_two]; simp [A, b, x]
    rw [socpLhsNorm_def, hv, EuclideanSpace.norm_eq]; simp
  have hrhs : c 0 ⬝ᵥ x + d 0 = 1 := by simp [c, d, x, dotProduct]
  have hfeas : ∀ i : Fin 1, socpLhsNorm (A i) (b i) x ≤ c i ⬝ᵥ x + d i := fun i ↦ by
    fin_cases i; rw [hnorm, hrhs]
  have hrank : socpRank A b c d x = 1 := by
    rw [socpRank_apply, socpActiveCount_apply, socpZeroActiveCount_apply]
    have hact : (Finset.univ.filter fun i : Fin 1 ↦
        socpLhsNorm (A i) (b i) x = c i ⬝ᵥ x + d i).card = 1 := by
      have : (Finset.univ.filter fun i : Fin 1 ↦
          socpLhsNorm (A i) (b i) x = c i ⬝ᵥ x + d i) = Finset.univ := by
        ext i; fin_cases i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (hnorm.trans hrhs.symm)
      rw [this]; simp
    have hzero : (Finset.univ.filter fun i : Fin 1 ↦
        socpLhsNorm (A i) (b i) x = 0 ∧ c i ⬝ᵥ x + d i = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i; simp [hnorm]
    rw [hact, hzero]
  exact ⟨(hpRank_socpLorentzPoint A b c d hfeas).trans hrank, hrank⟩

end Papers.arxiv_2207_11299
