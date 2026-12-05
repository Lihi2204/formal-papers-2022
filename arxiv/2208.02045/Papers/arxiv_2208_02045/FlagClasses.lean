module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02045.Defs
public import Papers.arxiv_2208_02045.FlagAlgebras
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# 5-Vertex Flag Algebra Classes and Integer SOS Reduction

This module classifies all `1024` labelled simple graphs on `Fin 5` into the `34` isomorphism
classes `J₀, …, J₃₃`, verifies automorphism counts, injective `C₄`/`C₅ᶜ` counts, and glued-flag
coefficients by kernel `decide`, and reduces `isCommonPair_of_flagCertificates` for `(C₄, C₅)` to
positive semidefiniteness via integer rank-1 SOS decompositions and a pure-integer `34`-class
inequality. All results are proved under standard Lean axioms without `sorry` or `native_decide`.

## Main declarations

- `pairBit`, `maskAdj`, `maskGraph`, `graphMask`, `maskGraph_graphMask`: 10-bit mask encoding of
  `SimpleGraph (Fin 5)`.
- `repMask`, `repGraph`, `autVal`, `c4InjCount`, `c5ComplInjCount`: the `34` canonical
  representatives and their verified combinatorial invariants.
- `permFn`, `permInvFn`, `permOfIdx`, `permEquivFin120`: computable indexing of
  `Equiv.Perm (Fin 5)`.
- `maskToClass`, `maskToPermIdx`, `exists_repGraph_iso`, `classOfGraph`, `repGraph_of_iso`,
  `orbit_count_repGraph`, `autCard_repGraph`, `repGraph_iso_iff_eq`: `1024`-graph
  classification.
- `injHomDensity_cycleGraph_four_repGraph`, `injHomDensity_cycleGraph_five_repGraph_compl`:
  verified injective homomorphism densities for `C₄` and `C₅ᶜ`.
- `gluedMask`, `gluedClsIdx`, `gluedPermIdx`, `gluedGraph_iso_repGraph`, `flagCoeff_repGraph`:
  classification of the `512` glued graphs and evaluation of `flagCoeff`.
- `posSemidef_of_nat_sos`, `flagInequalityAt`, `flagQuadSum`,
  `isCommonPair_cycleGraph_four_five_of_scaledInt`: integer SOS PSD lemma and integer certificate
  reduction for `(C₄, C₅)`.

## Source correspondence

- `common1.tex:163-755, 1127-1232, 1274-1283` (5-vertex isomorphism classes, `t_inj`, double
  counting `c(F_{i,a}, F_{i,b}, J)`, and `lem:flagLem` reduction) -> `repGraph`,
  `autCard_repGraph`, `injHomDensity_cycleGraph_four_repGraph`,
  `injHomDensity_cycleGraph_five_repGraph_compl`, `flagCoeff_repGraph`, `posSemidef_of_nat_sos`,
  `isCommonPair_cycleGraph_four_five_of_scaledInt`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_02045

open Finset SimpleGraph TauCeti.DenseGraphLimits

section Pow2Helpers

private def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => allPow2 p d lo && allPow2 p d (lo + (1 <<< d))

private def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + (1 <<< d))

private lemma allPow2_iff (p : ℕ → Bool) :
    ∀ (d lo : ℕ), allPow2 p d lo = true ↔ ∀ k < 2 ^ d, p (lo + k) = true
  | 0, lo => by simp [allPow2]
  | d + 1, lo => by
    have ih := allPow2_iff p d
    simp only [allPow2, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hk1 : k < 2 ^ d
      · exact h1 k hk1
      · have hk2 : k - 2 ^ d < 2 ^ d := by omega
        have hadd : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        simpa [hadd] using h2 (k - 2 ^ d) hk2
    · intro h
      refine ⟨fun k hk ↦ h k (by omega), fun k hk ↦ ?_⟩
      simpa [Nat.add_assoc] using h (2 ^ d + k) (by omega)

private lemma forall_fin_of_allPow2 {n d : ℕ} (hn : n ≤ 2 ^ d) (p : Fin n → Bool)
    (h : allPow2 (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else true) d 0 = true) :
    ∀ i : Fin n, p i = true := by
  intro i
  have h1 := (allPow2_iff _ d 0).mp h i.val (lt_of_lt_of_le i.isLt hn)
  simpa [i.isLt] using h1

private lemma sumPow2_eq_sum_range (f : ℕ → ℕ) :
    ∀ (d lo : ℕ), sumPow2 f d lo = ∑ k ∈ Finset.range (2 ^ d), f (lo + k)
  | 0, lo => by simp [sumPow2]
  | d + 1, lo => by
    have ih := sumPow2_eq_sum_range f d
    simp only [sumPow2, Nat.shiftLeft_eq, one_mul, ih]
    rw [pow_succ', two_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_assoc]

private lemma card_filter_eq_sumPow2 {n d : ℕ} (hn : n ≤ 2 ^ d) (p : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ p i = true).card =
      sumPow2 (fun k ↦ if hk : k < n then (if p ⟨k, hk⟩ then 1 else 0) else 0) d 0 := by
  rw [sumPow2_eq_sum_range, Finset.card_filter]
  simp_rw [Nat.zero_add]
  have hsplit : (∑ k ∈ Finset.range (2 ^ d), if hk : k < n then (if p ⟨k, hk⟩ then 1 else 0)
      else 0) =
      ∑ k ∈ Finset.range n, (if hk : k < n then (if p ⟨k, hk⟩ then 1 else 0) else 0) := by
    rw [← Finset.sum_range_add_sum_Ico _ hn]
    have hzero : (∑ k ∈ Finset.Ico n (2 ^ d),
        if hk : k < n then (if p ⟨k, hk⟩ then 1 else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : ¬ k < n := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hkn]
    rw [hzero, add_zero]
  rw [hsplit]
  symm
  rw [← Fin.sum_univ_eq_sum_range
    (fun k ↦ if hk : k < n then (if p ⟨k, hk⟩ then 1 else 0) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

end Pow2Helpers

section MaskEncoding

/-- Bit index `0..9` of an unordered pair `{u, v} ⊆ Fin 5` (`10` on the diagonal). -/
def pairBit (u v : Fin 5) : ℕ :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 0, 4 | 4, 0 => 3
  | 1, 2 | 2, 1 => 4
  | 1, 3 | 3, 1 => 5
  | 1, 4 | 4, 1 => 6
  | 2, 3 | 3, 2 => 7
  | 2, 4 | 4, 2 => 8
  | 3, 4 | 4, 3 => 9
  | _, _ => 10

private lemma pairBit_symm (u v : Fin 5) : pairBit u v = pairBit v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Computable Boolean adjacency predicate for a 10-bit graph mask on `Fin 5`. -/
def maskAdj (m : ℕ) (u v : Fin 5) : Bool :=
  u != v && m.testBit (pairBit u v)

private lemma maskAdj_symm (m : ℕ) (u v : Fin 5) : maskAdj m u v = maskAdj m v u := by
  simp only [maskAdj, pairBit_symm u v, bne_comm]

private lemma maskAdj_irrefl (m : ℕ) (u : Fin 5) : maskAdj m u u = false := by
  simp [maskAdj]

/-- The `SimpleGraph (Fin 5)` encoded by a 10-bit mask `m`. -/
def maskGraph (m : ℕ) : SimpleGraph (Fin 5) where
  Adj u v := maskAdj m u v = true
  symm := ⟨fun u v h ↦ by simpa [maskAdj_symm m u v] using h⟩
  loopless := ⟨fun u h ↦ by simp [maskAdj_irrefl] at h⟩

/-- Adjacency characterization of `maskGraph`. -/
@[simp]
theorem maskGraph_adj (m : ℕ) (u v : Fin 5) :
    (maskGraph m).Adj u v ↔ maskAdj m u v = true := Iff.rfl

instance instDecidableRelMaskGraphAdj (m : ℕ) : DecidableRel (maskGraph m).Adj := fun u v ↦
  inferInstanceAs (Decidable (maskAdj m u v = true))

private def boolBit (b : Bool) (n : ℕ) : ℕ :=
  if b then 2 * n + 1 else 2 * n

private lemma boolBit_lt {b : Bool} {n k : ℕ} (hn : n < k) : boolBit b n < 2 * k := by
  cases b <;> simp [boolBit] <;> omega

private lemma testBit_boolBit_zero (b : Bool) (n : ℕ) : (boolBit b n).testBit 0 = b := by
  cases b <;> simp [boolBit, Nat.testBit_zero]

private lemma testBit_boolBit_succ (b : Bool) (n k : ℕ) :
    (boolBit b n).testBit (k + 1) = n.testBit k := by
  cases b
  · simp [boolBit, Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
  · have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [boolBit, Nat.testBit_succ, hdiv]

private def adjMaskVal (adj : Fin 5 → Fin 5 → Bool) : ℕ :=
  boolBit (adj 0 1) (boolBit (adj 0 2) (boolBit (adj 0 3) (boolBit (adj 0 4)
    (boolBit (adj 1 2) (boolBit (adj 1 3) (boolBit (adj 1 4) (boolBit (adj 2 3)
      (boolBit (adj 2 4) (boolBit (adj 3 4) 0)))))))))

private lemma adjMaskVal_lt (adj : Fin 5 → Fin 5 → Bool) : adjMaskVal adj < 1024 :=
  boolBit_lt (boolBit_lt (boolBit_lt (boolBit_lt (boolBit_lt (boolBit_lt
    (boolBit_lt (boolBit_lt (boolBit_lt (boolBit_lt (by decide : 0 < 1))))))))))

private lemma maskAdj_adjMaskVal (adj : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (u v : Fin 5) :
    maskAdj (adjMaskVal adj) u v = adj u v := by
  have h0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      let m := boolBit b0 (boolBit b1 (boolBit b2 (boolBit b3 (boolBit b4
        (boolBit b5 (boolBit b6 (boolBit b7 (boolBit b8 (boolBit b9 0)))))))))
      m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧ m.testBit 3 = b3 ∧
        m.testBit 4 = b4 ∧ m.testBit 5 = b5 ∧ m.testBit 6 = b6 ∧ m.testBit 7 = b7 ∧
        m.testBit 8 = b8 ∧ m.testBit 9 = b9 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
    simp only [testBit_boolBit_zero, testBit_boolBit_succ, and_self]
  have ht := h0 (adj 0 1) (adj 0 2) (adj 0 3) (adj 0 4) (adj 1 2) (adj 1 3) (adj 1 4)
    (adj 2 3) (adj 2 4) (adj 3 4)
  fin_cases u <;> fin_cases v
  · exact (hirr 0).symm ▸ maskAdj_irrefl _ 0
  · simp [maskAdj, pairBit, adjMaskVal, ht.1]
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.1]
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.1]
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.2.1]
  · simpa [maskAdj, pairBit, adjMaskVal, ht.1] using hsym 0 1
  · exact (hirr 1).symm ▸ maskAdj_irrefl _ 1
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.1]
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.1]
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.1]
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.1] using hsym 0 2
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.1] using hsym 1 2
  · exact (hirr 2).symm ▸ maskAdj_irrefl _ 2
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.2.1]
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.2.2.1]
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.1] using hsym 0 3
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.1] using hsym 1 3
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.2.1] using hsym 2 3
  · exact (hirr 3).symm ▸ maskAdj_irrefl _ 3
  · simp [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.2.2.2]
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.2.1] using hsym 0 4
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.1] using hsym 1 4
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.2.2.1] using hsym 2 4
  · simpa [maskAdj, pairBit, adjMaskVal, ht.2.2.2.2.2.2.2.2.2] using hsym 3 4
  · exact (hirr 4).symm ▸ maskAdj_irrefl _ 4

/-- The 10-bit mask encoding a decidable `SimpleGraph (Fin 5)`. -/
def graphMask (J : SimpleGraph (Fin 5)) [DecidableRel J.Adj] : Fin 1024 :=
  ⟨adjMaskVal (fun u v ↦ decide (J.Adj u v)), adjMaskVal_lt _⟩

/-- Decoding `graphMask J` via `maskGraph` recovers `J`. -/
theorem maskGraph_graphMask (J : SimpleGraph (Fin 5)) [DecidableRel J.Adj] :
    maskGraph (graphMask J).val = J := by
  ext u v
  have hsym : ∀ a b : Fin 5, decide (J.Adj a b) = decide (J.Adj b a) := fun a b ↦
    decide_eq_decide.mpr (J.adj_comm a b)
  have hirr : ∀ a : Fin 5, decide (J.Adj a a) = false := fun a ↦
    decide_eq_false (J.loopless.irrefl a)
  rw [maskGraph_adj, graphMask, maskAdj_adjMaskVal _ hsym hirr u v, decide_eq_true_iff]

private def adjMaskValPred (m : Fin 1024) : Bool :=
  adjMaskVal (maskAdj m.val) == m.val

private theorem adjMaskVal_maskAdj_check :
    allPow2 (fun m ↦ if hm : m < 1024 then adjMaskValPred ⟨m, hm⟩ else true) 10 0 = true := by
  decide

private lemma adjMaskVal_maskAdj (m : Fin 1024) : adjMaskVal (maskAdj m.val) = m.val := by
  have h := forall_fin_of_allPow2 (by decide : 1024 ≤ 2 ^ 10) adjMaskValPred
    adjMaskVal_maskAdj_check m
  simpa [adjMaskValPred] using h

/-- `graphMask (maskGraph m.val)` recovers `m`. -/
theorem graphMask_maskGraph (m : Fin 1024) : graphMask (maskGraph m.val) = m := by
  apply Fin.ext
  change adjMaskVal (fun u v ↦ decide (maskAdj m.val u v = true)) = m.val
  have heq : (fun u v ↦ decide (maskAdj m.val u v = true)) = maskAdj m.val := by
    funext u v; simp
  rw [heq, adjMaskVal_maskAdj]

/-- `maskGraph` is injective on `Fin 1024`. -/
theorem maskGraph_inj {m₁ m₂ : Fin 1024} (h : maskGraph m₁.val = maskGraph m₂.val) : m₁ = m₂ := by
  have hadj : maskAdj m₁.val = maskAdj m₂.val := by
    funext u v
    have hu := congrArg (fun G : SimpleGraph (Fin 5) ↦ G.Adj u v) h
    simp only [maskGraph_adj, eq_iff_iff] at hu
    exact Bool.eq_iff_iff.mpr hu
  have hv : adjMaskVal (maskAdj m₁.val) = adjMaskVal (maskAdj m₂.val) :=
    congrArg adjMaskVal hadj
  rw [adjMaskVal_maskAdj m₁, adjMaskVal_maskAdj m₂] at hv
  exact Fin.ext hv

end MaskEncoding

section Representatives

/-- Canonical 10-bit masks of the `34` isomorphism classes `J₀, …, J₃₃` on `Fin 5`. -/
def repMask (s : Fin 34) : ℕ :=
  if s.val < 17 then (0x3b0dc1f2e03a0d81d05c0f0701504c070500300400 >>> (s.val * 10)) &&& 1023
  else (0x3ff7fdef3fcfe37cbf1fcdd33cbb2dc7e0fcdc2e43e >>> ((s.val - 17) * 10)) &&& 1023

/-- Every canonical representative mask is `< 1024`. -/
theorem repMask_lt (s : Fin 34) : repMask s < 1024 := by
  revert s; decide

/-- The `34` canonical representative graphs `J₀, …, J₃₃` on `Fin 5`. -/
def repGraph (s : Fin 34) : SimpleGraph (Fin 5) :=
  maskGraph (repMask s)

/-- Definitional formula for `repGraph`. -/
theorem repGraph_def (s : Fin 34) : repGraph s = maskGraph (repMask s) := by rfl

/-- Adjacency characterization of `repGraph`. -/
@[simp]
theorem repGraph_adj (s : Fin 34) (u v : Fin 5) :
    (repGraph s).Adj u v ↔ maskAdj (repMask s) u v = true := Iff.rfl

instance instDecidableRelRepGraphAdj (s : Fin 34) : DecidableRel (repGraph s).Adj := fun u v ↦
  decidable_of_iff (maskAdj (repMask s) u v = true) (repGraph_adj s u v).symm

/-- Verified automorphism group order `|Aut(J_s)|` for each `s : Fin 34`. -/
def autVal (s : Fin 34) : ℕ :=
  match s.val with
  | 0 => 120 | 1 => 12 | 2 => 4 | 3 => 8 | 4 => 6 | 5 => 12
  | 6 => 2 | 7 => 4 | 8 => 24 | 9 => 2 | 10 => 2 | 11 => 8
  | 12 => 2 | 13 => 12 | 14 => 4 | 15 => 4 | 16 => 2 | 17 => 2
  | 18 => 2 | 19 => 10 | 20 => 2 | 21 => 12 | 22 => 24 | 23 => 2
  | 24 => 8 | 25 => 2 | 26 => 12 | 27 => 6 | 28 => 2 | 29 => 4
  | 30 => 4 | 31 => 8 | 32 => 12 | _ => 120

/-- `autVal s` is strictly positive for all `s : Fin 34`. -/
theorem autVal_pos (s : Fin 34) : 0 < autVal s := by
  revert s; decide

/-- `autVal s` divides `120` for all `s : Fin 34`. -/
theorem autVal_dvd (s : Fin 34) : autVal s ∣ 120 := by
  revert s; decide

/-- Verified injective homomorphism count `hom_inj(C₄, J_s)` for each `s : Fin 34`. -/
def c4InjCount (s : Fin 34) : ℕ :=
  match s.val with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0
  | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 8
  | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 8 | 16 => 0 | 17 => 8
  | 18 => 0 | 19 => 0 | 20 => 8 | 21 => 24 | 22 => 24 | 23 => 8
  | 24 => 0 | 25 => 8 | 26 => 24 | 27 => 24 | 28 => 16 | 29 => 24
  | 30 => 40 | 31 => 40 | 32 => 72 | _ => 120

/-- Verified injective homomorphism count `hom_inj(C₅, J_sᶜ)` for each `s : Fin 34`. -/
def c5ComplInjCount (s : Fin 34) : ℕ :=
  match s.val with
  | 0 => 120 | 1 => 60 | 2 => 20 | 3 => 40 | 4 => 0 | 5 => 0
  | 6 => 10 | 7 => 20 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0
  | 12 => 10 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0
  | 18 => 0 | 19 => 10 | 20 => 0 | 21 => 0 | 22 => 0 | 23 => 0
  | 24 => 0 | 25 => 0 | 26 => 0 | 27 => 0 | 28 => 0 | 29 => 0
  | 30 => 0 | 31 => 0 | 32 => 0 | _ => 0

end Representatives

section Permutations

private def permChunk (c : ℕ) : ℕ :=
  match c with
  | 0 => 0x10a6142c44582e20cc40c6842d070a11941384350851911321c444688
  | 1 => 0x9c05a80a8c18982e20634094e045c05a81950266068c0546118c1898
  | 2 => 0xc285310b4210a32846444cc09950331064388b11111a30345c08c611
  | 3 => 0x1c2988508ca8194e02a30517026604630a16138428c84138507086a1
  | 4 => 0x10a0d421c44305c4438833130622c44c88818d111a10b50168c0d421a
  | 5 => 0xc4c889885380a6604e109850b4216222e045a80b8816540d1819883
  | 6 => 0xc231306340c29888b10b4232844c88d11015190a308c6818ca11a223
  | _ => 0xa7084e045c40b8507110e02d421a8195182a161464281331066068c

/-- Underlying function `Fin 5 → Fin 5` of the `p`-th permutation (`p : Fin 120`). -/
def permFn (p : Fin 120) (x : Fin 5) : Fin 5 :=
  let c := p.val / 15
  let r := p.val % 15
  ⟨((permChunk c >>> (r * 15 + x.val * 3)) &&& 7) % 5, Nat.mod_lt _ (by decide)⟩

private def permInvChunk (c : ℕ) : ℕ :=
  match c with
  | 0 => 0x10a6198842d04cc0a161a30445870a1194138428c86a111321c444688
  | 1 => 0x9c05460b5018982e20634094e02a305a80c4c171031a08b8118c32a0
  | 2 => 0x620cb8118c245888c0d942428366050b0932228436889110dc214642
  | 3 => 0x9831405b40c8816e02a30526215032d08620cb8118c225310a819684
  | 4 => 0x10265888c0d12838508cb0a18132c44606910e22236429084d911421a
  | 5 => 0x8171031b05480a6c18a02d20cc4216c232045b10a8194838508cb0a1
  | 6 => 0x222c38508ca09c2146435088990e22234484e10a321a8444c871111a
  | _ => 0xa7015182d406260b8818d045c08c61950429866210b41330285868c

/-- Inverse function `Fin 5 → Fin 5` of the `p`-th permutation (`p : Fin 120`). -/
def permInvFn (p : Fin 120) (x : Fin 5) : Fin 5 :=
  let c := p.val / 15
  let r := p.val % 15
  ⟨((permInvChunk c >>> (r * 15 + x.val * 3)) &&& 7) % 5, Nat.mod_lt _ (by decide)⟩

private def idxOfPermFn (f : Fin 5 → Fin 5) : Fin 120 :=
  let a0 := (f 0).val
  let a1 := (f 1).val
  let a2 := (f 2).val
  let a3 := (f 3).val
  let d0 := a0
  let d1 := a1 - (if a0 < a1 then 1 else 0)
  let d2 := a2 - (if a0 < a2 then 1 else 0) - (if a1 < a2 then 1 else 0)
  let d3 := a3 - (if a0 < a3 then 1 else 0) - (if a1 < a3 then 1 else 0) -
    (if a2 < a3 then 1 else 0)
  ⟨(((d0 * 4 + d1) * 3 + d2) * 2 + d3) % 120, Nat.mod_lt _ (by decide)⟩

private def permInvLeftSub (p : Fin 120) (x : Fin 5) : Bool :=
  permInvFn p (permFn p x) == x

private def permInvLeftPred (p : Fin 120) : Bool :=
  allPow2 (fun x ↦ if hx : x < 5 then permInvLeftSub p ⟨x, hx⟩ else true) 3 0

private def permInvRightSub (p : Fin 120) (x : Fin 5) : Bool :=
  permFn p (permInvFn p x) == x

private def permInvRightPred (p : Fin 120) : Bool :=
  allPow2 (fun x ↦ if hx : x < 5 then permInvRightSub p ⟨x, hx⟩ else true) 3 0

private def idxOfPermPred (p : Fin 120) : Bool :=
  idxOfPermFn (permFn p) == p

private theorem permInvFn_permFn_check :
    allPow2 (fun p ↦ if hp : p < 120 then permInvLeftPred ⟨p, hp⟩ else true) 7 0 = true := by
  decide

private theorem permFn_permInvFn_check :
    allPow2 (fun p ↦ if hp : p < 120 then permInvRightPred ⟨p, hp⟩ else true) 7 0 = true := by
  decide

private theorem idxOfPermFn_permFn_check :
    allPow2 (fun p ↦ if hp : p < 120 then idxOfPermPred ⟨p, hp⟩ else true) 7 0 = true := by
  decide

private lemma permInvFn_permFn (p : Fin 120) (x : Fin 5) : permInvFn p (permFn p x) = x := by
  have hp := forall_fin_of_allPow2 (by decide : 120 ≤ 2 ^ 7) permInvLeftPred
    permInvFn_permFn_check p
  have hx := forall_fin_of_allPow2 (by decide : 5 ≤ 2 ^ 3) (permInvLeftSub p) hp x
  simpa [permInvLeftSub] using hx

private lemma permFn_permInvFn (p : Fin 120) (x : Fin 5) : permFn p (permInvFn p x) = x := by
  have hp := forall_fin_of_allPow2 (by decide : 120 ≤ 2 ^ 7) permInvRightPred
    permFn_permInvFn_check p
  have hx := forall_fin_of_allPow2 (by decide : 5 ≤ 2 ^ 3) (permInvRightSub p) hp x
  simpa [permInvRightSub] using hx

private lemma idxOfPermFn_permFn (p : Fin 120) : idxOfPermFn (permFn p) = p := by
  have hp := forall_fin_of_allPow2 (by decide : 120 ≤ 2 ^ 7) idxOfPermPred
    idxOfPermFn_permFn_check p
  simpa [idxOfPermPred] using hp

/-- The permutation `Equiv.Perm (Fin 5)` indexed by `p : Fin 120`. -/
def permOfIdx (p : Fin 120) : Equiv.Perm (Fin 5) where
  toFun := permFn p
  invFun := permInvFn p
  left_inv := permInvFn_permFn p
  right_inv := permFn_permInvFn p

/-- `permOfIdx` is injective on `Fin 120`. -/
theorem permOfIdx_injective : Function.Injective permOfIdx := by
  intro p q h
  have hf : permFn p = permFn q := congrArg (fun σ : Equiv.Perm (Fin 5) ↦ (σ : Fin 5 → Fin 5)) h
  rw [← idxOfPermFn_permFn p, ← idxOfPermFn_permFn q, hf]

private lemma permOfIdx_bijective : Function.Bijective permOfIdx :=
  (Fintype.bijective_iff_injective_and_card permOfIdx).mpr
    ⟨permOfIdx_injective, by rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]; decide⟩

/-- Equivalence between `Equiv.Perm (Fin 5)` and `Fin 120`. -/
noncomputable def permEquivFin120 : Equiv.Perm (Fin 5) ≃ Fin 120 :=
  (Equiv.ofBijective permOfIdx permOfIdx_bijective).symm

private lemma permOfIdx_permEquivFin120 (σ : Equiv.Perm (Fin 5)) :
    permOfIdx (permEquivFin120 σ) = σ :=
  Equiv.apply_symm_apply (Equiv.ofBijective permOfIdx permOfIdx_bijective) σ

private lemma permEquivFin120_permOfIdx (p : Fin 120) :
    permEquivFin120 (permOfIdx p) = p :=
  Equiv.symm_apply_apply (Equiv.ofBijective permOfIdx permOfIdx_bijective) p

private lemma permFn_permEquivFin120 (σ : Equiv.Perm (Fin 5)) (x : Fin 5) :
    permFn (permEquivFin120 σ) x = σ x := by
  change (permOfIdx (permEquivFin120 σ)) x = σ x
  rw [permOfIdx_permEquivFin120]

end Permutations

section Classification

private def maskChunk (hi : ℕ) : ℕ :=
  match hi with
  | 0 => 0x412102084020220d081842410020c081042010010604002000
  | 1 => 0x70628014007024871808c043004861800c0030029e08c04c01
  | 2 => 0x470828212286045021c20c103044881810a802043020cd04c81
  | 3 => 0xa004412008c0080030d946c7007802cd12c86304b018c09202
  | 4 => 0x6709282922c6064891818a842065031c28c143063030cd84cc1
  | 5 => 0x2a01441a00cc027812cd92cc60280130d14687324b118c89242
  | 6 => 0x8a044421e10b0a80530e92d460880430e12d06305181ce09302
  | 7 => 0xd0054e2871132a1944d9ccca30a1844d1cc8a3073028c11804
  | 8 => 0x1871224714506185121860e4831848c1470c9821832408606f01
  | 9 => 0xca0c4032230c0c825283189470c7a424316f063c49e11b0d382
  | 10 => 0x10a0e40420a0a1088e30418a07107a625012804105be19c0d402
  | 11 => 0xd8c5c12e21200b864802400d00b3c3d91f409607ce26413205
  | 12 => 0xc2d4912500c3e93d30f9b74730918359194876064f1e40f803
  | 13 => 0xe07640320133ebbd45ba554c30bb04992328c6084f2a415806
  | 14 => 0x4e0a6512f01104c824dd2560c34bb24992148a608c832515886
  | 15 => 0xf0074d38d1930e3164c31a5230dc85d92929060a484241d809
  | 16 => 0x1a713247945461a48d1478c9c21a5131868e4c31a32508686f41
  | 17 => 0xea0d403a234c0e7a524396f460e824283989073e49f11b8d3c2
  | 18 => 0x2c2c491a504c32919359994c73c93c30f1b7076264e1e48f843
  | 19 => 0x2e06640b205332bb1499a32cc3cbbc45b2550c6284e2a495846
  | 20 => 0x12a0f404a0a4a127a7250928441288f30498a47125bf19c8d442
  | 21 => 0x2d8d5c1ae25202b3d3d99f44902b87480a404d627cf26493245
  | 22 => 0x6e0b651af05136bb3499a14ca06c834dda564c628c9325958c6
  | 23 => 0x2f0174db8d5932dc95d9a92d032e3064cb1a1262a494249d849
  | 24 => 0x24a123c92248b2682b249990c62482a249190863c52a10f0f682
  | 25 => 0xcd2a5032aa913ea2538fa2f4a3ca2438f22f0a3c71e21b15984
  | 26 => 0x18e2c5ca3319118cc44862778c48bbc41e2570a6c8d42a719b06
  | 27 => 0xcf247033b0993ce1e61bb3bd23cdbc5272f5106ca4e3a721989
  | 28 => 0x1ae2d5cab31d14abbd41ea574a1acc5486a77cc6e8d52a799b46
  | 29 => 0xef25703bb0d93edbd527af5503ee1f61b33b926ea4f3a7a19c9
  | 30 => 0xfc67603b01562eed671b3c5160eec67133c1160ae64702380b
  | 31 => 0x101e7cc3fc1d62f4f724b9a5760f4e72439a1760d665302980f
  | 32 => 0x2071624812405225171888ca42205161880ca02203960c807001
  | 33 => 0x8c2a48e2470d4293f31a994474093e31a19407406da1e60f903
  | 34 => 0x14a104051ea0914890305170061482629112884146261dd0d482
  | 35 => 0x8e0864e2ed1208c844daa334c40bbe45a2140a7095632615906
  | 36 => 0x16a114059ea4916827291928c41689130597046166271dd8d4c2
  | 37 => 0xae0964eaed5242bbf45aa144a0ac854da2330c7295732695946
  | 38 => 0x8d905c22d00f0ab8b49a9f4c908b8a49a1f4890890436613305
  | 39 => 0x8f0474e373173ae3365aa935038e3265a2931038c664a61d909
  | 40 => 0x28a143cb20b89288942cb191862882c25014b04286441900f702
  | 41 => 0x1ce2a5c73309224cc3447276cc4cbbe41c2358a7c95a2a819b86
  | 42 => 0x10d2c51128a0e10aac4512300a40a263901c808408be29c15a04
  | 43 => 0x10f267103881810ec465d33c5240dbe51c2940ea0bd642821a09
  | 44 => 0x20e2f5d42f0102ecc5460257ca20cc749d2360a209dd32919c06
  | 45 => 0x4fc375a3bc197aebd572b3bd164eee6592ba11c0ced4712388b
  | 46 => 0x14f287113701414ec66692f61044e2261d2948e70cec4a921a89
  | 47 => 0x50207da3d49c34fed76639ad764f5071935a1494e665f12988f
  | 48 => 0x2aa153cba0bc92a82d25094b442a8952cb991c62a6451908f742
  | 49 => 0x1ee2b5c7b30d24ebbf41ca35ca26cc2447a768c7e95b2a899bc6
  | 50 => 0x22e2e5d4af05022cc649da364a2ccc4460a578a229dc32999c46
  | 51 => 0x6fc275abbc5966eef659aba5178ebc57233b91c2cec471a38cb
  | 52 => 0x12d2d511a8a4e42a273909c84812aad451a304a428bf29c95a44
  | 53 => 0x12f27710b885842dbf51ca944e12ec565db3c12a2bd7428a1a49
  | 54 => 0x16f29711b705446e2361da94ce16ec7669af65072ced4a9a1ac9
  | 55 => 0x70217dabd4dc66f51719b5a5436fec766b9a9796e675f1a98cf
  | 56 => 0x24d9258b2f18f26bc33caa574924bc23ca257092495a2491b685
  | 57 => 0x24f2a6c93b69756e4351eb36d054e4251e3369054c5a3b025c89
  | 58 => 0x28f2c6d73919428edc5e03379058e445163170e7ccdc43125d09
  | 59 => 0x190427933f71c48fda731bbd5778f3c6ab39b94a8e6c5302fb0f
  | 60 => 0x2af2d6d7b91d45ae45516b174e2aedd5e0b37d07ecdd431a5d49
  | 61 => 0x1b043793bf75c7af3d6abb9bd44afdb7313bd17aae6d530afb4f
  | 62 => 0x210467a03d01a52fdf72cb9c5450fde72c39c14c0ef25f22fc0f
  | _ => 0x10da82641c1e9306d7b1bda5b9106c7b13da1bc0f666f037816

/-- Canonical isomorphism class `0..33` of the `10`-bit mask `m : Fin 1024`. -/
def maskToClass (m : Fin 1024) : Fin 34 :=
  ⟨((maskChunk (m.val >>> 4) >>> ((m.val &&& 15) * 13)) &&& 63) % 34,
    Nat.mod_lt _ (by decide)⟩

/-- Witnessing permutation index for `maskGraph m.val ≃g repGraph (maskToClass m)`. -/
def maskToPermIdx (m : Fin 1024) : Fin 120 :=
  ⟨(((maskChunk (m.val >>> 4) >>> ((m.val &&& 15) * 13)) >>> 6) &&& 127) % 120,
    Nat.mod_lt _ (by decide)⟩

/-- Decidable check that `permFn p` is a graph isomorphism `maskGraph m₁ ≃g maskGraph m₂`. -/
def isMaskIsoPairs (m₁ m₂ : ℕ) (p : Fin 120) : Bool :=
  let q0 := permFn p 0
  let q1 := permFn p 1
  let q2 := permFn p 2
  let q3 := permFn p 3
  let q4 := permFn p 4
  (maskAdj m₁ 0 1 == maskAdj m₂ q0 q1) &&
  (maskAdj m₁ 0 2 == maskAdj m₂ q0 q2) &&
  (maskAdj m₁ 0 3 == maskAdj m₂ q0 q3) &&
  (maskAdj m₁ 0 4 == maskAdj m₂ q0 q4) &&
  (maskAdj m₁ 1 2 == maskAdj m₂ q1 q2) &&
  (maskAdj m₁ 1 3 == maskAdj m₂ q1 q3) &&
  (maskAdj m₁ 1 4 == maskAdj m₂ q1 q4) &&
  (maskAdj m₁ 2 3 == maskAdj m₂ q2 q3) &&
  (maskAdj m₁ 2 4 == maskAdj m₂ q2 q4) &&
  (maskAdj m₁ 3 4 == maskAdj m₂ q3 q4)

private lemma isMaskIsoPairs_iff (m₁ m₂ : ℕ) (p : Fin 120) :
    isMaskIsoPairs m₁ m₂ p = true ↔
      ∀ u v : Fin 5, maskAdj m₁ u v = maskAdj m₂ (permFn p u) (permFn p v) := by
  constructor
  · intro h u v
    simp only [isMaskIsoPairs, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
    fin_cases u <;> fin_cases v <;> dsimp <;>
      first
      | simp [maskAdj_irrefl]
      | assumption
      | rwa [maskAdj_symm m₁, maskAdj_symm m₂]
  · intro h
    simp only [isMaskIsoPairs, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 1, h 0 2⟩, h 0 3⟩, h 0 4⟩, h 1 2⟩, h 1 3⟩, h 1 4⟩, h 2 3⟩, h 2 4⟩, h 3 4⟩

/-- Graph isomorphism `maskGraph m₁ ≃g maskGraph m₂` constructed from `isMaskIsoPairs`. -/
def maskIsoOfPairs {m₁ m₂ : ℕ} {p : Fin 120} (h : isMaskIsoPairs m₁ m₂ p = true) :
    maskGraph m₁ ≃g maskGraph m₂ where
  toEquiv := permOfIdx p
  map_rel_iff' := by
    intro u v
    have heq := (isMaskIsoPairs_iff m₁ m₂ p).mp h u v
    change maskAdj m₂ (permFn p u) (permFn p v) = true ↔ maskAdj m₁ u v = true
    rw [heq]

private def maskToClassPred (m : Fin 1024) : Bool :=
  isMaskIsoPairs m.val (repMask (maskToClass m)) (maskToPermIdx m)

private theorem maskToClass_spec_check :
    allPow2 (fun m ↦ if hm : m < 1024 then maskToClassPred ⟨m, hm⟩ else true) 10 0 = true := by
  decide

/-- Every `m : Fin 1024` has `isMaskIsoPairs m.val (repMask (maskToClass m)) (maskToPermIdx m)`. -/
theorem maskToClass_spec (m : Fin 1024) :
    isMaskIsoPairs m.val (repMask (maskToClass m)) (maskToPermIdx m) = true :=
  forall_fin_of_allPow2 (by decide : 1024 ≤ 2 ^ 10) maskToClassPred maskToClass_spec_check m

/-- Canonical class index `0..33` of a decidable `SimpleGraph (Fin 5)`. -/
def classOfGraph (J : SimpleGraph (Fin 5)) [DecidableRel J.Adj] : Fin 34 :=
  maskToClass (graphMask J)

/-- Every decidable `SimpleGraph (Fin 5)` is isomorphic to `repGraph (classOfGraph J)`. -/
theorem repGraph_of_iso (J : SimpleGraph (Fin 5)) [DecidableRel J.Adj] :
    Nonempty (J ≃g repGraph (classOfGraph J)) := by
  let ψ : maskGraph (graphMask J).val ≃g repGraph (classOfGraph J) :=
    maskIsoOfPairs (maskToClass_spec (graphMask J))
  rw [maskGraph_graphMask J] at ψ
  exact ⟨ψ⟩

/-- Every `SimpleGraph (Fin 5)` is isomorphic to `repGraph s` for some `s : Fin 34`. -/
theorem exists_repGraph_iso (J : SimpleGraph (Fin 5)) :
    ∃ s : Fin 34, Nonempty (J ≃g repGraph s) := by
  classical
  exact ⟨classOfGraph J, repGraph_of_iso J⟩

private def autCountPred (s : Fin 34) : Bool :=
  sumPow2 (fun p ↦
    if hp : p < 120 then
      if isMaskIsoPairs (repMask s) (repMask s) ⟨p, hp⟩ then 1 else 0
    else 0) 7 0 == autVal s

private theorem autCount_check :
    allPow2 (fun s ↦ if hs : s < 34 then autCountPred ⟨s, hs⟩ else true) 6 0 = true := by
  decide

private def orbitCountPred (s : Fin 34) : Bool :=
  sumPow2 (fun m ↦
    if hm : m < 1024 then
      if maskToClass ⟨m, hm⟩ == s then 1 else 0
    else 0) 10 0 == 120 / autVal s

private theorem orbitCount_check :
    allPow2 (fun s ↦ if hs : s < 34 then orbitCountPred ⟨s, hs⟩ else true) 6 0 = true := by
  decide

/-- Number of labelled graphs on `Fin 5` classified as `s` equals `120 / autVal s`. -/
theorem orbit_count_repGraph (s : Fin 34) :
    (Finset.univ.filter fun m : Fin 1024 ↦ maskToClass m = s).card = 120 / autVal s := by
  have h := forall_fin_of_allPow2 (by decide : 34 ≤ 2 ^ 6) orbitCountPred orbitCount_check s
  change (sumPow2 _ 10 0 == 120 / autVal s) = true at h
  rw [beq_iff_eq] at h
  have hfilt : (Finset.univ.filter fun m : Fin 1024 ↦ maskToClass m = s) =
      Finset.univ.filter fun m : Fin 1024 ↦ (maskToClass m == s) = true := by
    ext m; simp
  rw [hfilt, card_filter_eq_sumPow2 (by decide : 1024 ≤ 2 ^ 10)]
  exact h

/-- Automorphism count `autCard (repGraph s)` equals `autVal s`. -/
theorem autCard_repGraph (s : Fin 34) : autCard (repGraph s) = autVal s := by
  have e : (repGraph s ≃g repGraph s) ≃
      {p : Fin 120 // isMaskIsoPairs (repMask s) (repMask s) p = true} :=
    { toFun := fun φ ↦ ⟨permEquivFin120 φ.toEquiv, (isMaskIsoPairs_iff _ _ _).mpr fun u v ↦ by
        have hrel : (repGraph s).Adj (φ u) (φ v) ↔ (repGraph s).Adj u v := φ.map_rel_iff
        simp only [repGraph_adj] at hrel
        have hu : maskAdj (repMask s) u v = maskAdj (repMask s) (φ u) (φ v) :=
          Bool.eq_iff_iff.mpr hrel.symm
        simpa [permFn_permEquivFin120] using hu⟩
      invFun := fun ⟨p, hp⟩ ↦ maskIsoOfPairs hp
      left_inv := fun φ ↦ by
        apply RelIso.ext
        intro x
        exact permFn_permEquivFin120 φ.toEquiv x
      right_inv := fun ⟨p, hp⟩ ↦ by
        ext
        exact congrArg Fin.val (permEquivFin120_permOfIdx p) }
  rw [autCard_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := forall_fin_of_allPow2 (by decide : 34 ≤ 2 ^ 6) autCountPred autCount_check s
  change (sumPow2 _ 7 0 == autVal s) = true at h
  rw [beq_iff_eq] at h
  rw [card_filter_eq_sumPow2 (by decide : 120 ≤ 2 ^ 7)]
  exact h

/-- Two canonical representatives `repGraph s₁` and `repGraph s₂` are isomorphic iff `s₁ = s₂`. -/
theorem repGraph_iso_iff_eq {s₁ s₂ : Fin 34} :
    Nonempty (repGraph s₁ ≃g repGraph s₂) ↔ s₁ = s₂ := by
  classical
  refine ⟨fun ⟨ψ⟩ ↦ ?_, fun h ↦ h ▸ ⟨SimpleGraph.Iso.refl⟩⟩
  by_contra hne
  let f : Fin 1024 → SimpleGraph (Fin 5) := fun m ↦ maskGraph m.val
  have hf : Function.Injective f := fun _ _ h ↦ maskGraph_inj h
  let A₁ := Finset.univ.filter fun m : Fin 1024 ↦ maskToClass m = s₁
  let A₂ := Finset.univ.filter fun m : Fin 1024 ↦ maskToClass m = s₂
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ hne (h1.symm.trans h2)
  let B : Finset (SimpleGraph (Fin 5)) :=
    Finset.univ.filter fun H : SimpleGraph (Fin 5) ↦ Nonempty (repGraph s₂ ≃g H)
  have hsub : (A₁ ∪ A₂).image f ⊆ B := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨m, hm, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · have hm1' : maskToClass m = s₁ := (Finset.mem_filter.mp hm1).2
      have hφ : maskGraph m.val ≃g repGraph s₁ := hm1' ▸ maskIsoOfPairs (maskToClass_spec m)
      exact ⟨(hφ.trans ψ).symm⟩
    · have hm2' : maskToClass m = s₂ := (Finset.mem_filter.mp hm2).2
      have hφ : maskGraph m.val ≃g repGraph s₂ := hm2' ▸ maskIsoOfPairs (maskToClass_spec m)
      exact ⟨hφ.symm⟩
  have hle : A₁.card + A₂.card ≤ B.card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_image_of_injective _ hf]
    exact Finset.card_le_card hsub
  have hB : B.card * autVal s₂ = 120 := by
    have hc := card_iso_fin_five_mul_autCard (repGraph s₂)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, autCard_repGraph] at hc
    exact hc
  have hB_eq : B.card = 120 / autVal s₂ := by
    have hpos : 0 < autVal s₂ := autVal_pos s₂
    exact (Nat.div_eq_of_eq_mul_left hpos hB.symm).symm
  rw [orbit_count_repGraph s₁, orbit_count_repGraph s₂, hB_eq] at hle
  have hpos1 : 0 < 120 / autVal s₁ :=
    Nat.div_pos (Nat.le_of_dvd (by decide) (autVal_dvd s₁)) (autVal_pos s₁)
  omega

/-- Every `SimpleGraph (Fin 5)` is isomorphic to a unique `repGraph s`. -/
theorem existsUnique_repGraph_iso (J : SimpleGraph (Fin 5)) :
    ∃! s : Fin 34, Nonempty (J ≃g repGraph s) := by
  rcases exists_repGraph_iso J with ⟨s, hs⟩
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  rcases hs with ⟨φ⟩
  rcases ht with ⟨ψ⟩
  exact (repGraph_iso_iff_eq.mp ⟨φ.symm.trans ψ⟩).symm

end Classification

section CycleDensities

private def isC4Perm (m : ℕ) (p : Fin 120) : Bool :=
  let q0 := permFn p 0
  let q1 := permFn p 1
  let q2 := permFn p 2
  let q3 := permFn p 3
  maskAdj m q0 q1 && maskAdj m q1 q2 && maskAdj m q2 q3 && maskAdj m q3 q0

private def isC5ComplPerm (m : ℕ) (p : Fin 120) : Bool :=
  let q0 := permFn p 0
  let q1 := permFn p 1
  let q2 := permFn p 2
  let q3 := permFn p 3
  let q4 := permFn p 4
  !(maskAdj m q0 q1) && !(maskAdj m q1 q2) && !(maskAdj m q2 q3) &&
    !(maskAdj m q3 q4) && !(maskAdj m q4 q0)

private def c4CountPred (s : Fin 34) : Bool :=
  sumPow2 (fun p ↦
    if hp : p < 120 then
      if isC4Perm (repMask s) ⟨p, hp⟩ then 1 else 0
    else 0) 7 0 == c4InjCount s

private def c5ComplCountPred (s : Fin 34) : Bool :=
  sumPow2 (fun p ↦
    if hp : p < 120 then
      if isC5ComplPerm (repMask s) ⟨p, hp⟩ then 1 else 0
    else 0) 7 0 == c5ComplInjCount s

private theorem c4Count_check :
    allPow2 (fun s ↦ if hs : s < 34 then c4CountPred ⟨s, hs⟩ else true) 6 0 = true := by
  decide

private theorem c5ComplCount_check :
    allPow2 (fun s ↦ if hs : s < 34 then c5ComplCountPred ⟨s, hs⟩ else true) 6 0 = true := by
  decide

private lemma perm_fin5_eq_of_castSucc {σ₁ σ₂ : Equiv.Perm (Fin 5)}
    (h : ∀ u : Fin 4, σ₁ u.castSucc = σ₂ u.castSucc) : σ₁ = σ₂ := by
  apply Equiv.ext
  intro x
  induction x using Fin.lastCases with
  | cast u => exact h u
  | last =>
    by_contra hne
    have hmem : σ₁ (Fin.last 4) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.image_univ_of_surjective σ₂.surjective] at hmem
    rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
    induction y using Fin.lastCases with
    | last => exact hne hy.symm
    | cast u =>
      have : σ₁ u.castSucc = σ₁ (Fin.last 4) := by rw [h u, hy]
      exact Fin.castSucc_ne_last u (σ₁.injective this)

private lemma extendInjFin4_diff_nonempty (f : Fin 4 → Fin 5) (hf : Function.Injective f) :
    (Finset.univ \ Finset.image f Finset.univ).Nonempty := by
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ hf]
  decide

private noncomputable def extendInjFin4Fun (f : Fin 4 → Fin 5) (hf : Function.Injective f) :
    Fin 5 → Fin 5 :=
  Fin.lastCases (extendInjFin4_diff_nonempty f hf).choose f

private lemma extendInjFin4Fun_bijective (f : Fin 4 → Fin 5) (hf : Function.Injective f) :
    Function.Bijective (extendInjFin4Fun f hf) := by
  refine (Fintype.bijective_iff_injective_and_card (extendInjFin4Fun f hf)).mpr ⟨?_, rfl⟩
  let hne := extendInjFin4_diff_nonempty f hf
  let y := hne.choose
  have hy : y ∉ Finset.image f Finset.univ := (Finset.mem_sdiff.mp hne.choose_spec).2
  intro a b hab
  induction a using Fin.lastCases with
  | cast u =>
    induction b using Fin.lastCases with
    | cast v =>
      have ha : extendInjFin4Fun f hf u.castSucc = f u := Fin.lastCases_castSucc u
      have hb : extendInjFin4Fun f hf v.castSucc = f v := Fin.lastCases_castSucc v
      rw [ha, hb] at hab
      exact congrArg Fin.castSucc (hf hab)
    | last =>
      exfalso
      apply hy
      have ha : extendInjFin4Fun f hf u.castSucc = f u := Fin.lastCases_castSucc u
      have hb : extendInjFin4Fun f hf (Fin.last 4) = y := Fin.lastCases_last
      rw [ha, hb] at hab
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hab⟩
  | last =>
    induction b using Fin.lastCases with
    | cast v =>
      exfalso
      apply hy
      have ha : extendInjFin4Fun f hf (Fin.last 4) = y := Fin.lastCases_last
      have hb : extendInjFin4Fun f hf v.castSucc = f v := Fin.lastCases_castSucc v
      rw [ha, hb] at hab
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hab.symm⟩
    | last => rfl

private noncomputable def extendInjFin4 (f : Fin 4 → Fin 5) (hf : Function.Injective f) :
    Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (extendInjFin4Fun f hf) (extendInjFin4Fun_bijective f hf)

private lemma extendInjFin4_castSucc (f : Fin 4 → Fin 5) (hf : Function.Injective f) (u : Fin 4) :
    extendInjFin4 f hf u.castSucc = f u := by
  simp only [extendInjFin4, Equiv.ofBijective_apply, extendInjFin4Fun]
  exact Fin.lastCases_castSucc u

private lemma extendInjFin4_eq_of_perm {σ : Equiv.Perm (Fin 5)}
    (f : Fin 4 → Fin 5) (hf : Function.Injective f) (h : ∀ u : Fin 4, f u = σ u.castSucc) :
    extendInjFin4 f hf = σ :=
  perm_fin5_eq_of_castSucc fun u ↦ (extendInjFin4_castSucc f hf u).trans (h u)

private lemma isC4Perm_iff_hom (s : Fin 34) (p : Fin 120) :
    isC4Perm (repMask s) p = true ↔
      ∀ u v : Fin 4, (SimpleGraph.cycleGraph 4).Adj u v →
        (repGraph s).Adj (permFn p u.castSucc) (permFn p v.castSucc) := by
  constructor
  · intro h u v huv
    simp only [isC4Perm, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h01, h12⟩, h23⟩, h30⟩
    fin_cases u <;> fin_cases v <;> dsimp
    all_goals try exact absurd huv (by decide)
    all_goals simp only [repGraph_adj]
    all_goals first | assumption | rwa [maskAdj_symm]
  · intro h
    simp only [isC4Perm, Bool.and_eq_true, ← repGraph_adj]
    exact ⟨⟨⟨h 0 1 (by decide), h 1 2 (by decide)⟩, h 2 3 (by decide)⟩, h 3 0 (by decide)⟩

/-- Exact injective homomorphism density `t_inj(C₄, repGraph s) = c4InjCount s / 120`. -/
theorem injHomDensity_cycleGraph_four_repGraph (s : Fin 34) :
    injHomDensity (SimpleGraph.cycleGraph 4) (repGraph s) = (c4InjCount s : ℝ) / 120 := by
  have he : {φ : SimpleGraph.cycleGraph 4 →g repGraph s // Function.Injective φ} ≃
      {p : Fin 120 // isC4Perm (repMask s) p = true} :=
    { toFun := fun ⟨φ, hφ⟩ ↦
        let σ := extendInjFin4 φ hφ
        ⟨permEquivFin120 σ, (isC4Perm_iff_hom s (permEquivFin120 σ)).mpr fun u v huv ↦ by
          rw [permFn_permEquivFin120, permFn_permEquivFin120,
            extendInjFin4_castSucc, extendInjFin4_castSucc]
          exact φ.map_rel huv⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨{ toFun := fun u ↦ permFn p u.castSucc
           map_rel' := fun {_ _} huv ↦ (isC4Perm_iff_hom s p).mp hp _ _ huv },
          (permOfIdx p).injective.comp (Fin.castSucc_injective 4)⟩
      left_inv := fun ⟨φ, hφ⟩ ↦ by
        apply Subtype.ext
        apply RelHom.ext
        intro u
        dsimp
        rw [permFn_permEquivFin120, extendInjFin4_castSucc]
      right_inv := fun ⟨p, hp⟩ ↦ by
        apply Subtype.ext
        dsimp
        have hσ :
            extendInjFin4 (fun u : Fin 4 ↦ permFn p u.castSucc)
              ((permOfIdx p).injective.comp (Fin.castSucc_injective 4)) = permOfIdx p :=
          extendInjFin4_eq_of_perm _ _ (fun _ ↦ rfl)
        rw [hσ, permEquivFin120_permOfIdx] }
  rw [injHomDensity_eq_mul_factorial_div _ _ (by decide), Nat.card_congr he,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun p : Fin 120 ↦ isC4Perm (repMask s) p = true).card =
      c4InjCount s := by
    have h := forall_fin_of_allPow2 (by decide : 34 ≤ 2 ^ 6) c4CountPred c4Count_check s
    change (sumPow2 _ 7 0 == c4InjCount s) = true at h
    rw [beq_iff_eq] at h
    rw [card_filter_eq_sumPow2 (by decide : 120 ≤ 2 ^ 7)]
    exact h
  rw [hcard]
  norm_num

private lemma isC5ComplPerm_iff_hom (s : Fin 34) (p : Fin 120) :
    isC5ComplPerm (repMask s) p = true ↔
      ∀ u v : Fin 5, (SimpleGraph.cycleGraph 5).Adj u v →
        (repGraph s)ᶜ.Adj (permFn p u) (permFn p v) := by
  have hne : ∀ {u v : Fin 5}, u ≠ v → permFn p u ≠ permFn p v := fun huv ↦
    (permOfIdx p).injective.ne huv
  constructor
  · intro h u v huv
    simp only [isC5ComplPerm, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h40⟩
    fin_cases u <;> fin_cases v <;> dsimp
    all_goals try exact absurd huv (by decide)
    all_goals simp only [SimpleGraph.compl_adj, repGraph_adj, Bool.not_eq_true]
    all_goals refine ⟨hne (by decide), ?_⟩
    all_goals first | assumption | rwa [maskAdj_symm]
  · intro h
    simp only [isC5ComplPerm, Bool.and_eq_true, Bool.not_eq_true']
    have h01 := ((SimpleGraph.compl_adj _ _ _).mp (h 0 1 (by decide))).2
    have h12 := ((SimpleGraph.compl_adj _ _ _).mp (h 1 2 (by decide))).2
    have h23 := ((SimpleGraph.compl_adj _ _ _).mp (h 2 3 (by decide))).2
    have h34 := ((SimpleGraph.compl_adj _ _ _).mp (h 3 4 (by decide))).2
    have h40 := ((SimpleGraph.compl_adj _ _ _).mp (h 4 0 (by decide))).2
    simp only [repGraph_adj, Bool.not_eq_true] at h01 h12 h23 h34 h40
    exact ⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h40⟩

/-- Exact injective homomorphism density `t_inj(C₅, (repGraph s)ᶜ) = c5ComplInjCount s / 120`. -/
theorem injHomDensity_cycleGraph_five_repGraph_compl (s : Fin 34) :
    injHomDensity (SimpleGraph.cycleGraph 5) (repGraph s)ᶜ = (c5ComplInjCount s : ℝ) / 120 := by
  have he : {φ : SimpleGraph.cycleGraph 5 →g (repGraph s)ᶜ // Function.Injective φ} ≃
      {p : Fin 120 // isC5ComplPerm (repMask s) p = true} :=
    { toFun := fun ⟨φ, hφ⟩ ↦
        let σ : Equiv.Perm (Fin 5) :=
          Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, rfl⟩)
        ⟨permEquivFin120 σ, (isC5ComplPerm_iff_hom s (permEquivFin120 σ)).mpr fun u v huv ↦ by
          rw [permFn_permEquivFin120, permFn_permEquivFin120]
          exact φ.map_rel huv⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨{ toFun := permFn p
           map_rel' := fun {_ _} huv ↦ (isC5ComplPerm_iff_hom s p).mp hp _ _ huv },
          (permOfIdx p).injective⟩
      left_inv := fun ⟨φ, hφ⟩ ↦ by
        apply Subtype.ext
        apply RelHom.ext
        intro u
        dsimp
        exact permFn_permEquivFin120 _ u
      right_inv := fun ⟨p, hp⟩ ↦ by
        apply Subtype.ext
        dsimp
        have hσ : ∀ hb, Equiv.ofBijective (permFn p) hb = permOfIdx p := fun _ ↦
          Equiv.ext fun _ ↦ rfl
        rw [hσ _, permEquivFin120_permOfIdx] }
  rw [injHomDensity_eq_mul_factorial_div _ _ (by decide), Nat.card_congr he,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun p : Fin 120 ↦ isC5ComplPerm (repMask s) p = true).card =
      c5ComplInjCount s := by
    have h := forall_fin_of_allPow2 (by decide : 34 ≤ 2 ^ 6) c5ComplCountPred c5ComplCount_check s
    change (sumPow2 _ 7 0 == c5ComplInjCount s) = true at h
    rw [beq_iff_eq] at h
    rw [card_filter_eq_sumPow2 (by decide : 120 ≤ 2 ^ 7)]
    exact h
  rw [hcard]
  norm_num

end CycleDensities

section GluedClassification

/-- 10-bit mask of the glued 5-vertex graph `gluedGraph i a b e45`. -/
def gluedMask (i : Fin 4) (a b : Fin 8) (e45 : Bool) : Fin 1024 :=
  ⟨adjMaskVal (gluedAdj i a b e45), adjMaskVal_lt _⟩

/-- Canonical isomorphism class `0..33` of `gluedGraph i a b e45`. -/
def gluedClsIdx (i : Fin 4) (a b : Fin 8) (e45 : Bool) : Fin 34 :=
  maskToClass (gluedMask i a b e45)

/-- Witnessing permutation index `0..119` for `gluedGraph i a b e45 ≃g repGraph ...`. -/
def gluedPermIdx (i : Fin 4) (a b : Fin 8) (e45 : Bool) : Fin 120 :=
  maskToPermIdx (gluedMask i a b e45)

private lemma gluedAdj_symm_aux (i : Fin 4) (a b : Fin 8) (e45 : Bool) (u v : Fin 5) :
    gluedAdj i a b e45 u v = gluedAdj i a b e45 v u :=
  Bool.eq_iff_iff.mpr (by simpa [gluedGraph_adj] using (gluedGraph i a b e45).adj_comm u v)

private lemma gluedAdj_irrefl_aux (i : Fin 4) (a b : Fin 8) (e45 : Bool) (u : Fin 5) :
    gluedAdj i a b e45 u u = false :=
  Bool.eq_false_iff.mpr fun h ↦
    (gluedGraph i a b e45).loopless.irrefl u ((gluedGraph_adj i a b e45 u u).mpr h)

/-- `maskGraph (gluedMask i a b e45).val` equals `gluedGraph i a b e45`. -/
theorem maskGraph_gluedMask (i : Fin 4) (a b : Fin 8) (e45 : Bool) :
    maskGraph (gluedMask i a b e45).val = gluedGraph i a b e45 := by
  ext u v
  rw [maskGraph_adj, gluedGraph_adj, gluedMask,
    maskAdj_adjMaskVal _ (gluedAdj_symm_aux i a b e45) (gluedAdj_irrefl_aux i a b e45) u v]

/-- Every glued graph `gluedGraph i a b e45` is isomorphic to `repGraph (gluedClsIdx i a b e45)`. -/
theorem gluedGraph_iso_repGraph (i : Fin 4) (a b : Fin 8) (e45 : Bool) :
    Nonempty (gluedGraph i a b e45 ≃g repGraph (gluedClsIdx i a b e45)) := by
  let ψ := maskIsoOfPairs (maskToClass_spec (gluedMask i a b e45))
  rw [maskGraph_gluedMask] at ψ
  exact ⟨ψ⟩

/-- Exact evaluation of `flagCoeff i a b (repGraph s)` using `gluedClsIdx` and `autVal`. -/
theorem flagCoeff_repGraph (i : Fin 4) (a b : Fin 8) (s : Fin 34) :
    flagCoeff i a b (repGraph s) =
      ((if gluedClsIdx i a b false = s ∨ gluedClsIdx i a b true = s
        then autVal s else 0 : ℕ) : ℝ) / 120 := by
  classical
  rw [flagCoeff_def, autCard_repGraph]
  have hF : Nonempty (gluedGraph i a b false ≃g repGraph s) ↔ gluedClsIdx i a b false = s := by
    rcases gluedGraph_iso_repGraph i a b false with ⟨φ⟩
    constructor
    · intro ⟨ψ⟩; exact repGraph_iso_iff_eq.mp ⟨φ.symm.trans ψ⟩
    · intro heq; subst heq; exact ⟨φ⟩
  have hT : Nonempty (gluedGraph i a b true ≃g repGraph s) ↔ gluedClsIdx i a b true = s := by
    rcases gluedGraph_iso_repGraph i a b true with ⟨φ⟩
    constructor
    · intro ⟨ψ⟩; exact repGraph_iso_iff_eq.mp ⟨φ.symm.trans ψ⟩
    · intro heq; subst heq; exact ⟨φ⟩
  simp only [hF, hT]
  split_ifs <;> simp

end GluedClassification

section IntegerReduction

private lemma list_sum_posSemidef {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (hL : ∀ A ∈ L, A.PosSemidef) : L.sum.PosSemidef := by
  induction L with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons A L ih =>
    simp only [List.sum_cons]
    exact (hL A (by simp)).add (ih fun B hB ↦ hL B (by simp [hB]))

private lemma map_int_list_sum {m n : ℕ} (L : List (Matrix (Fin m) (Fin n) ℤ)) :
    L.sum.map ((↑) : ℤ → ℝ) = (L.map fun A ↦ A.map ((↑) : ℤ → ℝ)).sum := by
  induction L with
  | nil => ext i j; simp
  | cons A L ih =>
    simp only [List.sum_cons, List.map_cons]
    ext i j
    simp [← ih]

/-- Positive semidefiniteness of `D⁻¹ • S` from a scaled integer rank-1 SOS decomposition
`(scale : ℤ) • S = ∑ t, (t.1 : ℤ) • vecMulVec t.2 t.2`. -/
theorem posSemidef_of_nat_sos {n : ℕ} (D scale : ℕ) (hscale : 0 < scale)
    (S : Matrix (Fin n) (Fin n) ℤ) (terms : List (ℕ × (Fin n → ℤ)))
    (hS : (scale : ℤ) • S =
      (terms.map fun t ↦ (t.1 : ℤ) • Matrix.vecMulVec t.2 t.2).sum) :
    (((D : ℝ)⁻¹ : ℝ) • S.map ((↑) : ℤ → ℝ)).PosSemidef := by
  let Sℝ : Matrix (Fin n) (Fin n) ℝ := S.map ((↑) : ℤ → ℝ)
  have hscaled : ((scale : ℤ) • S).map ((↑) : ℤ → ℝ) = (scale : ℝ) • Sℝ := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Int.cast_mul, Int.cast_natCast]
    rfl
  have hrhs : ((terms.map fun t ↦ (t.1 : ℤ) • Matrix.vecMulVec t.2 t.2).sum).map
      ((↑) : ℤ → ℝ) =
      (terms.map fun t ↦ (t.1 : ℝ) •
        Matrix.vecMulVec (fun k ↦ (t.2 k : ℝ)) (fun k ↦ (t.2 k : ℝ))).sum := by
    rw [map_int_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    ext i j
    dsimp only [Function.comp_apply]
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast]
  have hsum_psd : ((scale : ℝ) • Sℝ).PosSemidef := by
    have heq := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.map ((↑) : ℤ → ℝ)) hS
    rw [hscaled, hrhs] at heq
    rw [heq]
    refine list_sum_posSemidef _ fun A hA ↦ ?_
    rcases List.mem_map.mp hA with ⟨t, _, rfl⟩
    have hvv : (Matrix.vecMulVec (fun k ↦ (t.2 k : ℝ)) (fun k ↦ (t.2 k : ℝ))).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (fun k ↦ (t.2 k : ℝ))
    exact hvv.smul (Nat.cast_nonneg t.1)
  have hfactor : ((D : ℝ)⁻¹ : ℝ) • Sℝ = (((D : ℝ) * (scale : ℝ))⁻¹) • ((scale : ℝ) • Sℝ) := by
    have hsne : (scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hscale.ne'
    ext i j
    simp
    field_simp [hsne]
  rw [hfactor]
  have hnonneg : 0 ≤ ((D : ℝ) * (scale : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg scale))
  exact hsum_psd.smul hnonneg

/-- Computable entrywise rank-1 SOS sum `∑ t, t.1 * t.2 a * t.2 b`. -/
def sosEntrySum {n : ℕ} (terms : List (ℕ × (Fin n → ℤ))) (a b : Fin n) : ℤ :=
  (terms.map fun t ↦ (t.1 : ℤ) * (t.2 a * t.2 b)).sum

private lemma sos_list_sum_apply {n : ℕ} (terms : List (ℕ × (Fin n → ℤ))) (a b : Fin n) :
    ((terms.map fun t ↦ (t.1 : ℤ) • Matrix.vecMulVec t.2 t.2).sum) a b =
      sosEntrySum terms a b := by
  induction terms with
  | nil => simp [sosEntrySum]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, sosEntrySum] at ih ⊢
    omega

/-- Entrywise variant of `posSemidef_of_nat_sos` for fast kernel `decide` verification. -/
theorem posSemidef_of_nat_sos_entry {n : ℕ} (D scale : ℕ) (hscale : 0 < scale)
    (S : Matrix (Fin n) (Fin n) ℤ) (terms : List (ℕ × (Fin n → ℤ)))
    (hS : ∀ a b : Fin n, (scale : ℤ) * S a b = sosEntrySum terms a b) :
    (((D : ℝ)⁻¹ : ℝ) • S.map ((↑) : ℤ → ℝ)).PosSemidef :=
  posSemidef_of_nat_sos D scale hscale S terms
    (by ext a b; rw [Matrix.smul_apply, smul_eq_mul, sos_list_sum_apply, hS a b])

/-- Flag certificate inequality at a 5-vertex graph `J`. -/
def flagInequalityAt {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (M : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ) (p₁ p₂ : ℝ)
    (J : SimpleGraph (Fin 5)) : Prop :=
  p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
    injHomDensity H₁ J / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
    injHomDensity H₂ Jᶜ / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)) -
    ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * flagCoeff i a b J

/-- Definitional formula for `flagInequalityAt`. -/
theorem flagInequalityAt_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (M : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ) (p₁ p₂ : ℝ) (J : SimpleGraph (Fin 5)) :
    flagInequalityAt H₁ H₂ M p₁ p₂ J =
      (p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
        injHomDensity H₁ J / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
        injHomDensity H₂ Jᶜ / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)) -
        ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * flagCoeff i a b J) := by rfl

/-- Graph isomorphism invariance of `flagInequalityAt`. -/
theorem flagInequalityAt_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (M : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ) (p₁ p₂ : ℝ)
    {J₁ J₂ : SimpleGraph (Fin 5)} (ψ : J₁ ≃g J₂) :
    flagInequalityAt H₁ H₂ M p₁ p₂ J₁ ↔ flagInequalityAt H₁ H₂ M p₁ p₂ J₂ := by
  have h1 : injHomDensity H₁ J₁ = injHomDensity H₁ J₂ := injHomDensity_congr_right H₁ ψ
  have h2 : injHomDensity H₂ J₁ᶜ = injHomDensity H₂ J₂ᶜ :=
    injHomDensity_congr_right H₂ (isoCompl ψ)
  have hc : (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * flagCoeff i a b J₁) =
      ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * flagCoeff i a b J₂ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [flagCoeff_congr i a b ψ]
  simp only [flagInequalityAt_def, h1, h2, hc]

/-- Reduction of `isCommonPair_of_flagCertificates` to the `34` canonical representatives. -/
theorem isCommonPair_of_flagCertificates_repGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hV₁ : Fintype.card V₁ ≤ 5) (hV₂ : Fintype.card V₂ ≤ 5)
    (hH₁ : H₁ ≠ ⊥) (hH₂ : H₂ ≠ ⊥)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp12 : p₁ + p₂ = 1)
    (M : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ) (hM : ∀ i, (M i).PosSemidef)
    (h34 : ∀ s : Fin 34, flagInequalityAt H₁ H₂ M p₁ p₂ (repGraph s)) :
    IsCommonPair H₁ H₂ p₁ p₂ := by
  refine isCommonPair_of_flagCertificates H₁ H₂ hV₁ hV₂ hH₁ hH₂ hp₁ hp₂ hp12 M hM fun J ↦ ?_
  rcases exists_repGraph_iso J with ⟨s, ⟨ψ⟩⟩
  have h := (flagInequalityAt_congr H₁ H₂ M p₁ p₂ ψ).mpr (h34 s)
  rwa [flagInequalityAt_def] at h

private def sumInt8 (f : Fin 8 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private def sumInt4 (f : Fin 4 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3

private lemma sumInt8_eq (f : Fin 8 → ℤ) : sumInt8 f = ∑ a : Fin 8, f a := by
  simp [sumInt8, Fin.sum_univ_eight, add_assoc]

private lemma sumInt4_eq (f : Fin 4 → ℤ) : sumInt4 f = ∑ i : Fin 4, f i := by
  simp [sumInt4, Fin.sum_univ_four, add_assoc]

/-- Sum of scaled matrix entries `(S i a b)` contributing to `flagCoeff i a b (repGraph s)`. -/
def flagQuadSum (S : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ) (s : Fin 34) : ℤ :=
  sumInt4 fun i ↦ sumInt8 fun a ↦ sumInt8 fun b ↦
    if gluedClsIdx i a b false == s || gluedClsIdx i a b true == s then S i a b else 0

/-- Expansion of `flagQuadSum` as a `Finset.sum` over `Fin 4 × Fin 8 × Fin 8`. -/
theorem flagQuadSum_eq_sum (S : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ) (s : Fin 34) :
    flagQuadSum S s =
      ∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
        if gluedClsIdx i a b false = s ∨ gluedClsIdx i a b true = s then S i a b else 0 := by
  simp only [flagQuadSum, sumInt4_eq, sumInt8_eq, Bool.or_eq_true, beq_iff_eq]

/-- Evaluation of the scaled matrix flag sum at `repGraph s` via `flagQuadSum`. -/
theorem flagQuad_repGraph_eq (D₀ : ℕ) (S : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ) (s : Fin 34) :
    (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8,
        (((D₀ : ℝ)⁻¹ : ℝ) • (S i).map ((↑) : ℤ → ℝ)) a b * flagCoeff i a b (repGraph s)) =
      ((flagQuadSum S s : ℤ) : ℝ) * (autVal s : ℝ) / (120 * (D₀ : ℝ)) := by
  simp_rw [flagCoeff_repGraph]
  have hterm (i : Fin 4) (a b : Fin 8) :
      (((D₀ : ℝ)⁻¹ : ℝ) • (S i).map ((↑) : ℤ → ℝ)) a b *
          (((if gluedClsIdx i a b false = s ∨ gluedClsIdx i a b true = s
            then autVal s else 0 : ℕ) : ℝ) / 120) =
        ((if gluedClsIdx i a b false = s ∨ gluedClsIdx i a b true = s
          then S i a b else 0 : ℤ) : ℝ) * ((autVal s : ℝ) / (120 * (D₀ : ℝ))) := by
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [flagQuadSum_eq_sum]
  push_cast
  ring

/-- Pure-integer certificate reduction for `(C₄, C₅)` at rational weights `(p₁, p₂)`. -/
theorem isCommonPair_cycleGraph_four_five_of_scaledInt
    (p₁ p₂ : ℚ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp12 : p₁ + p₂ = 1)
    (D₀ : ℕ) (hD₀ : 0 < D₀) (S : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ)
    (hPSD : ∀ i : Fin 4, (((D₀ : ℝ)⁻¹ : ℝ) • (S i).map ((↑) : ℤ → ℝ)).PosSemidef)
    (h34 : ∀ s : Fin 34,
      (600 * p₁.num * (p₂.den : ℤ) + 480 * p₂.num * (p₁.den : ℤ)) *
          (D₀ : ℤ) * p₁.num ^ 3 * p₂.num ^ 4 ≤
        5 * (c4InjCount s : ℤ) * (D₀ : ℤ) * (p₁.den : ℤ) ^ 4 * (p₂.den : ℤ) * p₂.num ^ 4 +
        4 * (c5ComplInjCount s : ℤ) * (D₀ : ℤ) * (p₁.den : ℤ) * (p₂.den : ℤ) ^ 5 *
          p₁.num ^ 3 -
        20 * flagQuadSum S s * (autVal s : ℤ) * (p₁.den : ℤ) * (p₂.den : ℤ) *
          p₁.num ^ 3 * p₂.num ^ 4) :
    IsCommonPair (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5) (p₁ : ℝ) (p₂ : ℝ) := by
  let M : Fin 4 → Matrix (Fin 8) (Fin 8) ℝ := fun i ↦ ((D₀ : ℝ)⁻¹ : ℝ) • (S i).map ((↑) : ℤ → ℝ)
  have hH₁ : SimpleGraph.cycleGraph 4 ≠ ⊥ := by
    intro h
    have hadj : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
    simp [h] at hadj
  have hH₂ : SimpleGraph.cycleGraph 5 ≠ ⊥ := by
    intro h
    have hadj : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
    simp [h] at hadj
  refine isCommonPair_of_flagCertificates_repGraph (SimpleGraph.cycleGraph 4)
    (SimpleGraph.cycleGraph 5) (by decide) (by decide) hH₁ hH₂
    (Rat.cast_pos.mpr hp₁) (Rat.cast_pos.mpr hp₂) (by exact_mod_cast hp12) M hPSD fun s ↦ ?_
  rw [flagInequalityAt_def]
  have hc4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide
  have hc5 : (SimpleGraph.cycleGraph 5).edgeFinset.card = 5 := by decide
  rw [hc4, hc5, injHomDensity_cycleGraph_four_repGraph,
    injHomDensity_cycleGraph_five_repGraph_compl]
  simp only [Nat.cast_ofNat]
  rw [show (∑ i : Fin 4, ∑ a : Fin 8, ∑ b : Fin 8, M i a b * flagCoeff i a b (repGraph s)) =
      ((flagQuadSum S s : ℤ) : ℝ) * (autVal s : ℝ) / (120 * (D₀ : ℝ)) from
    flagQuad_repGraph_eq D₀ S s]
  have hn1 : (0 : ℝ) < p₁.num := Int.cast_pos.mpr (Rat.num_pos.mpr hp₁)
  have hn2 : (0 : ℝ) < p₂.num := Int.cast_pos.mpr (Rat.num_pos.mpr hp₂)
  have hd1 : (0 : ℝ) < p₁.den := Nat.cast_pos.mpr p₁.pos
  have hd2 : (0 : ℝ) < p₂.den := Nat.cast_pos.mpr p₂.pos
  have hD : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀
  let K : ℝ := 2400 * (D₀ : ℝ) * (p₁.den : ℝ) * (p₂.den : ℝ) * (p₁.num : ℝ) ^ 3 * (p₂.num : ℝ) ^ 4
  have hK : 0 < K := by positivity
  refine le_of_mul_le_mul_right ?_ hK
  have hp1_eq : (p₁ : ℝ) = (p₁.num : ℝ) / (p₁.den : ℝ) := Rat.cast_def p₁
  have hp2_eq : (p₂ : ℝ) = (p₂.num : ℝ) / (p₂.den : ℝ) := Rat.cast_def p₂
  have hlhs : ((p₁ : ℝ) / 4 + (p₂ : ℝ) / 5) * K =
      (((600 * p₁.num * (p₂.den : ℤ) + 480 * p₂.num * (p₁.den : ℤ)) *
        (D₀ : ℤ) * p₁.num ^ 3 * p₂.num ^ 4 : ℤ) : ℝ) := by
    rw [hp1_eq, hp2_eq]
    push_cast
    dsimp [K]
    field_simp [hd1.ne', hd2.ne']
    ring
  have hrhs :
      (((c4InjCount s : ℝ) / 120) / ((4 : ℝ) * (p₁ : ℝ) ^ (4 - 1)) +
        ((c5ComplInjCount s : ℝ) / 120) / ((5 : ℝ) * (p₂ : ℝ) ^ (5 - 1)) -
        ((flagQuadSum S s : ℤ) : ℝ) * (autVal s : ℝ) / (120 * (D₀ : ℝ))) * K =
      ((5 * (c4InjCount s : ℤ) * (D₀ : ℤ) * (p₁.den : ℤ) ^ 4 * (p₂.den : ℤ) * p₂.num ^ 4 +
        4 * (c5ComplInjCount s : ℤ) * (D₀ : ℤ) * (p₁.den : ℤ) * (p₂.den : ℤ) ^ 5 *
          p₁.num ^ 3 -
        20 * flagQuadSum S s * (autVal s : ℤ) * (p₁.den : ℤ) * (p₂.den : ℤ) *
          p₁.num ^ 3 * p₂.num ^ 4 : ℤ) : ℝ) := by
    rw [hp1_eq, hp2_eq]
    push_cast
    dsimp [K]
    field_simp [hd1.ne', hd2.ne', hn1.ne', hn2.ne', hD.ne']
    ring
  rw [hlhs, hrhs]
  exact_mod_cast h34 s

end IntegerReduction

end Papers.arxiv_2208_02045
