module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.Spencer
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.MaxIndepHitting
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.Combinatorics.SetFamily.KleitmanUniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import Papers.arxiv_2208_06858.KneserColoringBound

/-!
# Hamming-Ball Hitting Sets, `G_{m,t}`, and Chromatic Bounds (Section 4 & Section 5)

This module formalizes the Hamming-distance graph construction `G_{m,t}` from Section 4
(Theorem `\ref{t13}`) and the chromatic-number remark from Section 5 of
Alon–Friedgut–Kalai–Kindler:

1. **Hamming-distance graph `G_{m,t}`**: `hammingDistGraph m t` on `Fin m → Bool`, with induced
   Kneser subgraph embedding `kneserGraph (Fin m) (m / 2 + 1 - t) ↪g hammingDistGraph m t`.
2. **Independence number and maximum independent sets**: exact formula for
   `(hammingDistGraph m t).indepNum` and Kleitman-extremal characterization showing that
   `maxIndepSets` consists precisely of the `2^m` Hamming balls of radius `m / 2 - t`, yielding
   the covering-radius equivalence for hitting sets.
3. **Lower bound `Ω(t^2)`**: proved via Spencer's signed-vector discrepancy theorem.
4. **Upper bound `O(t^2)` and Theorem `\ref{t13}`**: proved via an explicit binomial tail lower
   bound on `{0, 1}^{4t^2}`, greedy covering by radius-`(2t^2 - t)` Hamming balls, and
   complementary constant extensions on the remaining `m - 4t^2` coordinates.
5. **Chromatic bounds**: `2t ≤ χ(G_{m,t}) ≤ h(G_{m,t}) ≤ O(t^2)` and the weaker Kneser
   `2t ≤ h(G_{m,t})` bound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2208_06858

open Finset

/-! ### 1. The Hamming-Distance Graph `G_{m,t}` and Kneser Embedding -/

section HammingDistGraph

/-- The Hamming-distance graph `G_{m,t}` on binary vectors `Fin m → Bool`, where two vertices
are adjacent iff their Hamming distance strictly exceeds `m - 2 * t`. -/
def hammingDistGraph (m t : ℕ) : SimpleGraph (Fin m → Bool) where
  Adj x y := m - 2 * t < hammingDist x y
  symm.symm _ _ h := by rwa [hammingDist_comm]
  loopless := ⟨fun x h ↦ by simp [hammingDist_self] at h⟩

/-- Definitional expansion of `hammingDistGraph` adjacency. -/
theorem hammingDistGraph_def (m t : ℕ) :
    (hammingDistGraph m t).Adj = fun x y ↦ m - 2 * t < hammingDist x y := by
  rw [hammingDistGraph]

/-- Adjacency characterization for `hammingDistGraph`. -/
@[simp, grind =]
theorem hammingDistGraph_adj {m t : ℕ} {x y : Fin m → Bool} :
    (hammingDistGraph m t).Adj x y ↔ m - 2 * t < hammingDist x y := by
  rw [hammingDistGraph_def]

private def finsetIndicator {m : ℕ} (S : Finset (Fin m)) : Fin m → Bool :=
  fun i ↦ decide (i ∈ S)

private lemma finsetIndicator_injective (m : ℕ) :
    Function.Injective (finsetIndicator (m := m)) := by
  intro S T hST
  ext i
  have hi := congrFun hST i
  simpa [finsetIndicator] using hi

private lemma hammingDist_finsetIndicator {m : ℕ} (S T : Finset (Fin m)) :
    hammingDist (finsetIndicator S) (finsetIndicator T) = (symmDiff S T).card := by
  rw [hammingDist]
  congr 1
  ext i
  simp only [finsetIndicator, mem_symmDiff]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

private lemma card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α]
    (S T : Finset α) : (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h1 : (S \ T).card + (S ∩ T).card = S.card := card_sdiff_add_card_inter S T
  have h2 : (T \ S).card + (T ∩ S).card = T.card := card_sdiff_add_card_inter T S
  have hsym : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
    rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [inter_comm] at h2
  omega

/-- Induced subgraph embedding of the Kneser graph `K(m, m / 2 + 1 - t)` into `G_{m,t}`
when `m` is even and `2 * t ≤ m`. -/
def kneserGraphEmbHammingDistGraph {m t : ℕ} (hm : Even m) (hmt : 2 * t ≤ m) :
    SimpleGraph.kneserGraph (Fin m) (m / 2 + 1 - t) ↪g hammingDistGraph m t where
  toFun S := finsetIndicator S.1
  inj' S T hST := Subtype.ext (finsetIndicator_injective m hST)
  map_rel_iff' {S T} := by
    obtain ⟨k, hk⟩ := hm
    have hk2 : m / 2 = k := by omega
    have hkt : t ≤ k := by omega
    have hk_pos : 1 ≤ m / 2 + 1 - t := by omega
    change (hammingDistGraph m t).Adj (finsetIndicator S.1) (finsetIndicator T.1) ↔
      (SimpleGraph.kneserGraph (Fin m) (m / 2 + 1 - t)).Adj S T
    rw [hammingDistGraph_adj, hammingDist_finsetIndicator,
      SimpleGraph.kneserGraph_adj_iff_disjoint hk_pos]
    have hsum := card_symmDiff_add_two_mul_card_inter S.1 T.1
    rw [S.2, T.2] at hsum
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega

/-- Evaluation of the Kneser embedding `kneserGraphEmbHammingDistGraph` at a coordinate. -/
@[simp]
theorem kneserGraphEmbHammingDistGraph_apply {m t : ℕ} (hm : Even m) (hmt : 2 * t ≤ m)
    (S : {s : Finset (Fin m) // s.card = m / 2 + 1 - t}) (i : Fin m) :
    kneserGraphEmbHammingDistGraph hm hmt S i = decide (i ∈ S.1) := by
  change finsetIndicator S.1 i = decide (i ∈ S.1)
  rfl

end HammingDistGraph

/-! ### 2. Independence Number, Maximum Independent Sets, and Covering Radius -/

section MaxIndepAndCovering

/-- Cardinality of a binary Hamming ball in `Fin m → Bool`. -/
theorem card_hammingBall_bool (m r : ℕ) (c : Fin m → Bool) :
    (TauCeti.hammingBall c r).card = ∑ i ∈ Finset.range (r + 1), m.choose i := by
  rw [TauCeti.card_hammingBall, TauCeti.hammingBallVolume_def, Fintype.card_bool,
    Fintype.card_fin]
  simp

/-- Every Hamming ball of radius `m / 2 - t` is an independent set of
`hammingDistGraph m t`. -/
theorem hammingBall_isIndepSet {m t : ℕ} (hm : Even m) (hmt : 2 * t ≤ m) (c : Fin m → Bool) :
    (hammingDistGraph m t).IsIndepSet
      (TauCeti.hammingBall c (m / 2 - t) : Set (Fin m → Bool)) := by
  intro x hx y hy _
  rw [mem_coe, TauCeti.mem_hammingBall] at hx hy
  rw [hammingDistGraph_adj]
  obtain ⟨k, hk⟩ := hm
  have htri : hammingDist x y ≤ hammingDist x c + hammingDist c y := hammingDist_triangle x c y
  rw [hammingDist_comm x c] at htri
  omega

/-- Exact independence number of `hammingDistGraph m t` (by Kleitman's diameter theorem). -/
theorem indepNum_hammingDistGraph {m t : ℕ} (ht : 1 ≤ t) (hm : Even m) (hmt : 2 * t ≤ m) :
    (hammingDistGraph m t).indepNum = ∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (hammingDistGraph m t).exists_isNIndepSet_indepNum
    have hcard : I.card = (hammingDistGraph m t).indepNum := hI.card_eq
    have hd : ∀ x ∈ I, ∀ y ∈ I, hammingDist x y ≤ m - 2 * t := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; simp [hammingDist_self]
      · have hnot : ¬ (hammingDistGraph m t).Adj x y := hI.isIndepSet hx hy hxy
        rw [hammingDistGraph_adj] at hnot
        omega
    rw [← hcard]
    exact Finset.card_le_sum_choose_of_hammingDist_le ht hmt hm hd
  · have hind := hammingBall_isIndepSet hm hmt (fun _ ↦ false)
    rw [← card_hammingBall_bool m (m / 2 - t) (fun _ ↦ false)]
    exact hind.card_le_indepNum

/-- Every Hamming ball of radius `m / 2 - t` is a maximum independent set of
`hammingDistGraph m t`. -/
theorem hammingBall_mem_maxIndepSets {m t : ℕ} (ht : 1 ≤ t) (hm : Even m) (hmt : 2 * t ≤ m)
    (c : Fin m → Bool) :
    TauCeti.hammingBall c (m / 2 - t) ∈ (hammingDistGraph m t).maxIndepFamily := by
  rw [SimpleGraph.mem_maxIndepFamily_iff]
  refine ⟨hammingBall_isIndepSet hm hmt c, ?_⟩
  rw [card_hammingBall_bool, indepNum_hammingDistGraph ht hm hmt]

/-- Characterization of all maximum independent sets of `hammingDistGraph m t` as the `2^m`
Hamming balls of radius `m / 2 - t`. -/
theorem maxIndepSets_hammingDistGraph_eq_hammingBalls {m t : ℕ} (ht : 1 ≤ t) (hm : Even m)
    (hmt : 2 * t + 2 ≤ m) {I : Finset (Fin m → Bool)} :
    I ∈ (hammingDistGraph m t).maxIndepFamily ↔
      ∃ c : Fin m → Bool, I = TauCeti.hammingBall c (m / 2 - t) := by
  constructor
  · intro hI
    rw [SimpleGraph.mem_maxIndepFamily_iff] at hI
    have hd : ∀ x ∈ I, ∀ y ∈ I, hammingDist x y ≤ m - 2 * t := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; simp [hammingDist_self]
      · have hnot : ¬ (hammingDistGraph m t).Adj x y := hI.1 hx hy hxy
        rw [hammingDistGraph_adj] at hnot
        omega
    have hcard : I.card = ∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i := by
      rw [hI.2, indepNum_hammingDistGraph ht hm (by omega)]
    exact Finset.exists_eq_hammingBall_of_hammingDist_le_of_card_eq ht hmt hm hd hcard
  · rintro ⟨c, rfl⟩
    exact hammingBall_mem_maxIndepSets ht hm (by omega) c

/-- A nonempty vertex set `H` hits all maximum independent sets of `hammingDistGraph m t` iff
`H` is nonempty and its covering radius is at most `m / 2 - t`. -/
theorem isMaxIndepHittingSet_hammingDistGraph_iff_coveringRadius_le {m t : ℕ} (ht : 1 ≤ t)
    (hm : Even m) (hmt : 2 * t + 2 ≤ m) {H : Finset (Fin m → Bool)} :
    (hammingDistGraph m t).IsMaxIndepTransversal H ↔
      H.Nonempty ∧ TauCeti.coveringRadius (H : Set (Fin m → Bool)) ≤ m / 2 - t := by
  constructor
  · intro hH
    have hne : H.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact (hammingDistGraph m t).not_isMaxIndepTransversal_empty hH
    refine ⟨hne, ?_⟩
    rw [TauCeti.coveringRadius_le_iff (Finset.coe_nonempty.mpr hne)]
    intro c
    rw [SimpleGraph.isMaxIndepTransversal_iff] at hH
    obtain ⟨h, hhH, hhc⟩ := hH (TauCeti.hammingBall c (m / 2 - t))
      (hammingBall_mem_maxIndepSets ht hm (by omega) c)
    rw [TauCeti.mem_hammingBall, hammingDist_comm] at hhc
    exact ⟨h, hhH, TauCeti.mem_hammingBall.mpr hhc⟩
  · rintro ⟨hne, hcov⟩
    rw [SimpleGraph.isMaxIndepTransversal_iff]
    intro I hI
    obtain ⟨c, rfl⟩ := (maxIndepSets_hammingDistGraph_eq_hammingBalls ht hm hmt).mp hI
    rw [TauCeti.coveringRadius_le_iff (Finset.coe_nonempty.mpr hne)] at hcov
    obtain ⟨h, hhH, hch⟩ := hcov c
    rw [TauCeti.mem_hammingBall, hammingDist_comm] at hch
    exact ⟨h, hhH, TauCeti.mem_hammingBall.mpr hch⟩

end MaxIndepAndCovering

/-! ### 3. Lower Bound `Ω(t^2)` via Spencer's Discrepancy Theorem -/

section LowerBound

private lemma sum_signVecOfBool_mul {m : ℕ} (x y : Fin m → Bool) :
    ∑ j : Fin m, Discrepancy.signVecOfBool x j * Discrepancy.signVecOfBool y j =
      (m : ℝ) - 2 * (hammingDist x y : ℝ) := by
  have hpt : ∀ j : Fin m,
      Discrepancy.signVecOfBool x j * Discrepancy.signVecOfBool y j =
        (1 : ℝ) - 2 * (if x j ≠ y j then (1 : ℝ) else 0) := by
    intro j
    rw [Discrepancy.signVecOfBool_apply, Discrepancy.signVecOfBool_apply]
    cases x j <;> cases y j <;> norm_num
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  congr 2
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- If `Discrepancy.spencerVecConst * √(H.card) < 2 * t`, Spencer's theorem produces a vertex
`y` whose radius-`(m / 2 - t)` Hamming ball is disjoint from `H`. -/
theorem exists_disjoint_hammingBall_of_spencerVecConst_mul_sqrt_lt {m t : ℕ}
    (hm : Even m) (hmt : 2 * t ≤ m) {H : Finset (Fin m → Bool)}
    (hsmall : Discrepancy.spencerVecConst * √(H.card : ℝ) < 2 * (t : ℝ)) :
    ∃ y : Fin m → Bool, Disjoint H (TauCeti.hammingBall y (m / 2 - t)) := by
  let v : ↥H → Fin m → ℝ := fun x j ↦ Discrepancy.signVecOfBool x.1 j
  have hv : ∀ x : ↥H, ∀ j : Fin m, v x j = 1 ∨ v x j = -1 := fun x j ↦
    Discrepancy.isSignVector_signVecOfBool x.1 j
  obtain ⟨ε, hε, hbd⟩ := Discrepancy.exists_isSignVector_sum_mul_le_sqrt_fintype
    (T := H.card) v hv (by simp)
  obtain ⟨y, rfl⟩ := Discrepancy.exists_bool_eq_signVecOfBool hε
  refine ⟨y, Finset.disjoint_left.mpr fun x hx hy ↦ ?_⟩
  rw [TauCeti.mem_hammingBall] at hy
  have hxy : |∑ j : Fin m, Discrepancy.signVecOfBool x j * Discrepancy.signVecOfBool y j| ≤
      Discrepancy.spencerVecConst * √(H.card : ℝ) := hbd ⟨x, hx⟩
  rw [sum_signVecOfBool_mul] at hxy
  have hlt : |(m : ℝ) - 2 * (hammingDist x y : ℝ)| < 2 * (t : ℝ) := hxy.trans_lt hsmall
  have hsub : (m : ℝ) - 2 * (hammingDist x y : ℝ) < 2 * (t : ℝ) :=
    (le_abs_self _).trans_lt hlt
  obtain ⟨k, hk⟩ := hm
  have hyk : hammingDist x y ≤ k - t := by
    rw [hammingDist_comm]
    omega
  have hyR : (hammingDist x y : ℝ) ≤ (k : ℝ) - (t : ℝ) := by
    have hkt : t ≤ k := by omega
    have hnat : hammingDist x y + t ≤ k := by omega
    have : (hammingDist x y : ℝ) + (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hmR : (m : ℝ) = 2 * (k : ℝ) := by
    have : m = 2 * k := by omega
    exact_mod_cast this
  linarith

/-- Explicit quadratic lower bound on `(hammingDistGraph m t).maxIndepHittingNum`. -/
theorem maxIndepHittingNum_hammingDistGraph_lower {m t : ℕ} (ht : 1 ≤ t) (hm : Even m)
    (hmt : 2 * t ≤ m) :
    (4 / Discrepancy.spencerVecConst ^ 2) * (t : ℝ) ^ 2 ≤
      ((hammingDistGraph m t).maxIndepHittingNum : ℝ) := by
  obtain ⟨H, hH, hcard⟩ := (hammingDistGraph m t).exists_isMaxIndepTransversal_card_eq
  have hge : 2 * (t : ℝ) ≤ Discrepancy.spencerVecConst * √(H.card : ℝ) := by
    by_contra! hlt
    obtain ⟨y, hdisj⟩ := exists_disjoint_hammingBall_of_spencerVecConst_mul_sqrt_lt hm hmt hlt
    have hmem := hammingBall_mem_maxIndepSets ht hm hmt y
    rw [SimpleGraph.isMaxIndepTransversal_def] at hH
    exact hH _ hmem hdisj
  have hC : 0 < Discrepancy.spencerVecConst := Discrepancy.spencerVecConst_pos
  have hsq : (2 * (t : ℝ)) ^ 2 ≤ (Discrepancy.spencerVecConst * √(H.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  have hsqL : (2 * (t : ℝ)) ^ 2 = 4 * (t : ℝ) ^ 2 := by ring
  have hsqR : (Discrepancy.spencerVecConst * √(H.card : ℝ)) ^ 2 =
      Discrepancy.spencerVecConst ^ 2 * (H.card : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hsqL, hsqR] at hsq
  have hC2 : 0 < Discrepancy.spencerVecConst ^ 2 := sq_pos_of_pos hC
  rw [← hcard, div_mul_eq_mul_div, div_le_iff₀ hC2]
  linarith

end LowerBound

/-! ### 4. Upper Bound `O(t^2)` via Greedy Covering and Theorem `\ref{t13}` -/

section UpperBound

private lemma binomial_step_le_ratio {t m : ℕ} (ht : 3 ≤ t) (hlo : 2 * t ^ 2 - 2 * t + 1 ≤ m)
    (hhi : m ≤ 2 * t ^ 2 - 1) :
    ((4 * t ^ 2).choose (m + 1) : ℝ) * ((t : ℝ) - 2) ≤
      (t : ℝ) * ((4 * t ^ 2).choose m : ℝ) := by
  have hm_lt : m < 4 * t ^ 2 := by
    have : 2 * t ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    omega
  have hchoose : ((4 * t ^ 2).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
      ((4 * t ^ 2).choose m : ℝ) * ((4 * t ^ 2 - m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (4 * t ^ 2) m
  have hNm_le : ((4 * t ^ 2 - m : ℕ) : ℝ) ≤ 2 * (t : ℝ) ^ 2 + 2 * (t : ℝ) - 1 := by
    have h2t : 2 * t ≤ 2 * t ^ 2 := by nlinarith
    have hNat : 4 * t ^ 2 - m ≤ 2 * t ^ 2 + 2 * t - 1 := by omega
    have h1 : 1 ≤ 2 * t ^ 2 + 2 * t := by nlinarith
    have hcast : ((4 * t ^ 2 - m : ℕ) : ℝ) ≤ ((2 * t ^ 2 + 2 * t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hNat
    have hsub : ((2 * t ^ 2 + 2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) ^ 2 + 2 * (t : ℝ) - 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    linarith
  have hm1_ge : 2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 2 ≤ ((m + 1 : ℕ) : ℝ) := by
    have h2t : 2 * t ≤ 2 * t ^ 2 := by nlinarith
    have hNat : 2 * t ^ 2 - 2 * t + 2 ≤ m + 1 := by omega
    have hcast : ((2 * t ^ 2 - 2 * t + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNat
    have hsub : ((2 * t ^ 2 - 2 * t + 2 : ℕ) : ℝ) = 2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 2 := by
      rw [Nat.cast_add, Nat.cast_sub h2t]; push_cast; ring
    linarith
  have htR : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht2pos : 0 < (t : ℝ) - 2 := by linarith
  have hm1pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpoly : (2 * (t : ℝ) ^ 2 + 2 * (t : ℝ) - 1) * ((t : ℝ) - 2) ≤
      (t : ℝ) * (2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 2) := by
    nlinarith
  have hcross : ((4 * t ^ 2 - m : ℕ) : ℝ) * ((t : ℝ) - 2) ≤ (t : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have h1 : ((4 * t ^ 2 - m : ℕ) : ℝ) * ((t : ℝ) - 2) ≤
        (2 * (t : ℝ) ^ 2 + 2 * (t : ℝ) - 1) * ((t : ℝ) - 2) :=
      mul_le_mul_of_nonneg_right hNm_le ht2pos.le
    have h2 : (t : ℝ) * (2 * (t : ℝ) ^ 2 - 2 * (t : ℝ) + 2) ≤ (t : ℝ) * ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hm1_ge (by linarith)
    exact h1.trans (hpoly.trans h2)
  have hmul : ((4 * t ^ 2).choose (m + 1) : ℝ) * ((t : ℝ) - 2) * ((m + 1 : ℕ) : ℝ) ≤
      (t : ℝ) * ((4 * t ^ 2).choose m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    calc ((4 * t ^ 2).choose (m + 1) : ℝ) * ((t : ℝ) - 2) * ((m + 1 : ℕ) : ℝ)
        = (((4 * t ^ 2).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * ((t : ℝ) - 2) := by ring
      _ = ((4 * t ^ 2).choose m : ℝ) * (((4 * t ^ 2 - m : ℕ) : ℝ) * ((t : ℝ) - 2)) := by
          rw [hchoose]; ring
      _ ≤ ((4 * t ^ 2).choose m : ℝ) * ((t : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg _)
      _ = (t : ℝ) * ((4 * t ^ 2).choose m : ℝ) * ((m + 1 : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hm1pos

private lemma binomial_jump_le_ratio {t k : ℕ} (ht : 3 ≤ t) (hk_lo : 2 * t ^ 2 - 2 * t + 1 ≤ k)
    (hk_hi : k + t ≤ 2 * t ^ 2) :
    ∀ s ≤ t, ((4 * t ^ 2).choose (k + s) : ℝ) * ((t : ℝ) - 2) ^ s ≤
      (t : ℝ) ^ s * ((4 * t ^ 2).choose k : ℝ) := by
  intro s hs
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_le : s ≤ t := Nat.le_of_succ_le hs
    have hih := ih hs_le
    have hlo : 2 * t ^ 2 - 2 * t + 1 ≤ k + s := by omega
    have hhi : k + s ≤ 2 * t ^ 2 - 1 := by omega
    have hstep := binomial_step_le_ratio ht hlo hhi
    have ht2nn : 0 ≤ (t : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have htnn : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
    calc ((4 * t ^ 2).choose (k + (s + 1)) : ℝ) * ((t : ℝ) - 2) ^ (s + 1)
        = (((4 * t ^ 2).choose (k + s + 1) : ℝ) * ((t : ℝ) - 2)) * ((t : ℝ) - 2) ^ s := by
          rw [Nat.add_assoc, pow_succ]; ring
      _ ≤ ((t : ℝ) * ((4 * t ^ 2).choose (k + s) : ℝ)) * ((t : ℝ) - 2) ^ s :=
          mul_le_mul_of_nonneg_right hstep (pow_nonneg ht2nn s)
      _ = (t : ℝ) * (((4 * t ^ 2).choose (k + s) : ℝ) * ((t : ℝ) - 2) ^ s) := by ring
      _ ≤ (t : ℝ) * ((t : ℝ) ^ s * ((4 * t ^ 2).choose k : ℝ)) :=
          mul_le_mul_of_nonneg_left hih htnn
      _ = (t : ℝ) ^ (s + 1) * ((4 * t ^ 2).choose k : ℝ) := by rw [pow_succ]; ring

private lemma ratio_pow_le_55 {t : ℕ} (ht : 3 ≤ t) :
    (t : ℝ) ^ t ≤ 55 * ((t : ℝ) - 2) ^ t := by
  by_cases ht3 : t = 3
  · subst ht3; norm_num
  · have ht4 : 4 ≤ t := by omega
    have htR4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    have ht2pos : 0 < (t : ℝ) - 2 := by linarith
    have ht2pow : 0 < ((t : ℝ) - 2) ^ t := pow_pos ht2pos t
    rw [← div_le_iff₀ ht2pow, ← div_pow]
    have hdiv : (t : ℝ) / ((t : ℝ) - 2) = 1 + 2 / ((t : ℝ) - 2) := by
      field_simp; ring
    rw [hdiv]
    have hexp1 : 1 + 2 / ((t : ℝ) - 2) ≤ Real.exp (2 / ((t : ℝ) - 2)) := by
      linarith [Real.add_one_le_exp (2 / ((t : ℝ) - 2))]
    have h0 : 0 ≤ 1 + 2 / ((t : ℝ) - 2) := by positivity
    have hexp_pow : (1 + 2 / ((t : ℝ) - 2)) ^ t ≤ Real.exp (4 : ℝ) := by
      calc (1 + 2 / ((t : ℝ) - 2)) ^ t
          ≤ (Real.exp (2 / ((t : ℝ) - 2))) ^ t := pow_le_pow_left₀ h0 hexp1 t
        _ = Real.exp ((t : ℝ) * (2 / ((t : ℝ) - 2))) := (Real.exp_nat_mul _ t).symm
        _ ≤ Real.exp 4 := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', div_le_iff₀ ht2pos]
          linarith
    have hexp4 : Real.exp (4 : ℝ) < 55 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h4]
      calc (Real.exp 1) ^ (4 : ℕ) < (2.7182818286 : ℝ) ^ (4 : ℕ) :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
        _ < 55 := by norm_num
    exact hexp_pow.trans hexp4.le

/-- Elementary binomial tail lower bound on `Fin (4 * t ^ 2) → Bool`: for every `t ≥ 1`, the
central Hamming ball of radius `2 * t ^ 2 - t` has cardinality at least
`2 ^ (4 * t ^ 2) / 112`. -/
theorem two_pow_four_mul_sq_le {t : ℕ} (ht : 1 ≤ t) :
    2 ^ (4 * t ^ 2) ≤ 112 * ∑ i ∈ Finset.range (2 * t ^ 2 - t + 1), (4 * t ^ 2).choose i := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · decide
  · have ht2' : 2 ≤ t := ht2
    rcases eq_or_lt_of_le ht2' with rfl | ht3
    · decide
    · set N := 4 * t ^ 2
      set M := 2 * t ^ 2
      have h2t : 2 * t ≤ M := by
        dsimp [M]; nlinarith
      have hsum_full : ∑ i ∈ Finset.range (N + 1), N.choose i = 2 ^ N := Nat.sum_range_choose N
      have hN_add : N + 1 = (M + 1) + M := by dsimp [N, M]; omega
      have hhalf : 2 ^ N ≤ 2 * ∑ i ∈ Finset.range (M + 1), N.choose i := by
        rw [← hsum_full, hN_add, Finset.sum_range_add]
        have hsym : ∑ j ∈ Finset.range M, N.choose (M + 1 + j) =
            ∑ j ∈ Finset.range M, N.choose j := by
          rw [← Finset.sum_range_reflect (fun j ↦ N.choose j) M]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hle : M + 1 + j ≤ N := by dsimp [N, M]; omega
          rw [← Nat.choose_symm hle]
          congr 1
          dsimp [N, M]
          omega
        have hle_sum : ∑ j ∈ Finset.range M, N.choose j ≤
            ∑ j ∈ Finset.range (M + 1), N.choose j := by
          rw [Finset.sum_range_succ]
          exact Nat.le_add_right _ _
        omega
      have hM_split : M + 1 = (M - t + 1) + t := by omega
      have htail_split : ∑ i ∈ Finset.range (M + 1), N.choose i =
          (∑ i ∈ Finset.range (M - t + 1), N.choose i) +
            ∑ j ∈ Finset.range t, N.choose (M - t + 1 + j) := by
        rw [hM_split, Finset.sum_range_add]
      have hR_split : ∑ i ∈ Finset.range (M - t + 1), N.choose i =
          (∑ i ∈ Finset.range (M - 2 * t + 1), N.choose i) +
            ∑ j ∈ Finset.range t, N.choose (M - 2 * t + 1 + j) := by
        have hMt_split : M - t + 1 = (M - 2 * t + 1) + t := by omega
        rw [hMt_split, Finset.sum_range_add]
      have hterm_le : ∀ j ∈ Finset.range t,
          N.choose (M - t + 1 + j) ≤ 55 * N.choose (M - 2 * t + 1 + j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        set k := M - 2 * t + 1 + j
        have hk_lo : 2 * t ^ 2 - 2 * t + 1 ≤ k := by dsimp [k, M]; omega
        have hk_hi : k + t ≤ 2 * t ^ 2 := by dsimp [k, M]; omega
        have hjump := binomial_jump_le_ratio ht3 hk_lo hk_hi t le_rfl
        have hkt : k + t = M - t + 1 + j := by dsimp [k, M]; omega
        rw [hkt] at hjump
        have h55 := ratio_pow_le_55 ht3
        have ht2pos : 0 < ((t : ℝ) - 2) ^ t := by
          have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
          have hsub : 0 < (t : ℝ) - 2 := by linarith
          positivity
        have hR : (N.choose (M - t + 1 + j) : ℝ) * ((t : ℝ) - 2) ^ t ≤
            (55 * (N.choose k : ℝ)) * ((t : ℝ) - 2) ^ t := by
          calc (N.choose (M - t + 1 + j) : ℝ) * ((t : ℝ) - 2) ^ t
              ≤ (t : ℝ) ^ t * (N.choose k : ℝ) := hjump
            _ ≤ (55 * ((t : ℝ) - 2) ^ t) * (N.choose k : ℝ) :=
                mul_le_mul_of_nonneg_right h55 (Nat.cast_nonneg _)
            _ = (55 * (N.choose k : ℝ)) * ((t : ℝ) - 2) ^ t := by ring
        have hR' : (N.choose (M - t + 1 + j) : ℝ) ≤ 55 * (N.choose k : ℝ) :=
          le_of_mul_le_mul_right hR ht2pos
        exact_mod_cast hR'
      have hsum_le : ∑ j ∈ Finset.range t, N.choose (M - t + 1 + j) ≤
          55 * ∑ j ∈ Finset.range t, N.choose (M - 2 * t + 1 + j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
      have hsub_le : ∑ j ∈ Finset.range t, N.choose (M - 2 * t + 1 + j) ≤
          ∑ i ∈ Finset.range (M - t + 1), N.choose i := by
        rw [hR_split]
        exact Nat.le_add_left _ _
      omega

private lemma double_sum_hammingBall_inter {n r : ℕ} (U : Finset (Fin n → Bool)) :
    ∑ x : Fin n → Bool, (TauCeti.hammingBall x r ∩ U).card =
      U.card * ∑ i ∈ Finset.range (r + 1), n.choose i := by
  have h1 : ∀ x : Fin n → Bool,
      (TauCeti.hammingBall x r ∩ U).card =
        ∑ y ∈ U, if y ∈ TauCeti.hammingBall x r then (1 : ℕ) else 0 := by
    intro x
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y ∈ U,
      (∑ x : Fin n → Bool, if y ∈ TauCeti.hammingBall x r then (1 : ℕ) else 0) =
        ∑ i ∈ Finset.range (r + 1), n.choose i := by
    intro y _
    have hcomm : ∀ x : Fin n → Bool,
        (if y ∈ TauCeti.hammingBall x r then (1 : ℕ) else 0) =
          if x ∈ TauCeti.hammingBall y r then 1 else 0 := by
      intro x
      simp only [TauCeti.mem_hammingBall, hammingDist_comm y x]
    simp_rw [hcomm]
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ : Finset (Fin n → Bool)).filter
        (fun x ↦ x ∈ TauCeti.hammingBall y r) = TauCeti.hammingBall y r := by
      ext x; simp
    rw [hfilt, card_hammingBall_bool]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

private lemma exists_good_center_hammingBall {B n r : ℕ} (hB : 0 < B)
    (hvol : 2 ^ n ≤ B * ∑ i ∈ Finset.range (r + 1), n.choose i)
    {U : Finset (Fin n → Bool)} (hU : U.Nonempty) :
    ∃ x : Fin n → Bool,
      (TauCeti.hammingBall x r ∩ U).Nonempty ∧
        B * (U \ TauCeti.hammingBall x r).card ≤ (B - 1) * U.card := by
  set V := ∑ i ∈ Finset.range (r + 1), n.choose i
  have hV_pos : 0 < V := by
    dsimp only [V]
    rw [← card_hammingBall_bool n r (fun _ ↦ false), Finset.card_pos]
    exact ⟨fun _ ↦ false, TauCeti.self_mem_hammingBall _ _⟩
  have havg : ∃ x : Fin n → Bool, U.card * V ≤ 2 ^ n * (TauCeti.hammingBall x r ∩ U).card := by
    by_contra! hlt
    have hsum_lt :
        ∑ x : Fin n → Bool, 2 ^ n * (TauCeti.hammingBall x r ∩ U).card <
          ∑ _x : Fin n → Bool, U.card * V :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hlt x
    rw [← Finset.mul_sum, double_sum_hammingBall_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum_lt
    exact (Nat.lt_irrefl _) hsum_lt
  obtain ⟨x, hx⟩ := havg
  set k := (TauCeti.hammingBall x r ∩ U).card
  have hBk : U.card ≤ B * k := by
    have hmul : U.card * V ≤ (B * k) * V := by
      calc U.card * V ≤ 2 ^ n * k := hx
        _ ≤ (B * V) * k := Nat.mul_le_mul_right k hvol
        _ = (B * k) * V := by ring
    exact Nat.le_of_mul_le_mul_right hmul hV_pos
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hBk
    have hUpos : 0 < U.card := hU.card_pos
    omega
  refine ⟨x, Finset.card_pos.mp hk_pos, ?_⟩
  have hdiff : (U \ TauCeti.hammingBall x r).card = U.card - k := by
    have hsum := Finset.card_sdiff_add_card_inter U (TauCeti.hammingBall x r)
    rw [Finset.inter_comm] at hsum
    omega
  have hk_le : k ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  rw [hdiff]
  have hB_ge : 1 ≤ B := hB
  zify [hk_le, hB_ge]
  have hBkZ : (U.card : ℤ) ≤ (B : ℤ) * (k : ℤ) := by exact_mod_cast hBk
  nlinarith

private lemma greedy_cover_aux {B n r : ℕ} (hB : 0 < B)
    (hvol : 2 ^ n ≤ B * ∑ i ∈ Finset.range (r + 1), n.choose i) :
    ∀ m : ℕ, ∀ U : Finset (Fin n → Bool), U.card ≤ m → U.Nonempty →
      ∃ S : Finset (Fin n → Bool),
        S.card ≤ Nat.floor ((B : ℝ) * Real.log (U.card : ℝ)) + 1 ∧
          ∀ z ∈ U, ∃ x ∈ S, z ∈ TauCeti.hammingBall x r := by
  intro m
  induction m with
  | zero =>
    intro U hm hU
    have : 0 < U.card := hU.card_pos
    omega
  | succ m ih =>
    intro U hm hU
    obtain ⟨x, hxne, hdrop⟩ := exists_good_center_hammingBall hB hvol hU
    set U' := U \ TauCeti.hammingBall x r
    by_cases hU' : U'.Nonempty
    · have hU'_lt : U'.card < U.card := by
        have hsum := Finset.card_sdiff_add_card_inter U (TauCeti.hammingBall x r)
        have hpos : 0 < (U ∩ TauCeti.hammingBall x r).card := by
          rw [Finset.inter_comm]
          exact hxne.card_pos
        change U'.card + (U ∩ TauCeti.hammingBall x r).card = U.card at hsum
        omega
      obtain ⟨S', hS'card, hS'cov⟩ := ih U' (by omega) hU'
      refine ⟨insert x S', ?_, ?_⟩
      · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
        have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU.card_pos
        have hU'pos : (0 : ℝ) < (U'.card : ℝ) := by exact_mod_cast hU'.card_pos
        have hdropR : (B : ℝ) * (U'.card : ℝ) ≤ ((B : ℝ) - 1) * (U.card : ℝ) := by
          have h1 : 1 ≤ B := hB
          have : ((B * U'.card : ℕ) : ℝ) ≤ (((B - 1) * U.card : ℕ) : ℝ) := by
            exact_mod_cast hdrop
          rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] at this
        have hdiv : (U'.card : ℝ) / (U.card : ℝ) ≤ 1 - 1 / (B : ℝ) := by
          rw [div_le_iff₀ hUpos]
          have :
              (1 - 1 / (B : ℝ)) * (U.card : ℝ) = ((B : ℝ) - 1) * (U.card : ℝ) / (B : ℝ) := by
            field_simp
          rw [this, le_div_iff₀ hBpos]
          linarith
        have hlog : Real.log (U'.card : ℝ) + 1 / (B : ℝ) ≤ Real.log (U.card : ℝ) := by
          have hsub : Real.log ((U'.card : ℝ) / (U.card : ℝ)) ≤
              (U'.card : ℝ) / (U.card : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hU'pos hUpos)
          rw [Real.log_div hU'pos.ne' hUpos.ne'] at hsub
          linarith
        have hBlog :
            (B : ℝ) * Real.log (U'.card : ℝ) + 1 ≤ (B : ℝ) * Real.log (U.card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog hBpos.le
          have hmul1 : (B : ℝ) * (1 / (B : ℝ)) = 1 := by field_simp
          linarith
        have hU'ge1 : (1 : ℝ) ≤ (U'.card : ℝ) := by exact_mod_cast hU'.card_pos
        have hnn : 0 ≤ (B : ℝ) * Real.log (U'.card : ℝ) :=
          mul_nonneg hBpos.le (Real.log_nonneg hU'ge1)
        have hfloor : Nat.floor ((B : ℝ) * Real.log (U'.card : ℝ)) + 1 ≤
            Nat.floor ((B : ℝ) * Real.log (U.card : ℝ)) := by
          rw [← Nat.floor_add_one hnn]
          exact Nat.floor_mono hBlog
        have hS : (insert x S').card ≤ S'.card + 1 := Finset.card_insert_le x S'
        omega
      · intro z hz
        by_cases hzx : z ∈ TauCeti.hammingBall x r
        · exact ⟨x, Finset.mem_insert_self x S', hzx⟩
        · have hzU' : z ∈ U' := Finset.mem_sdiff.mpr ⟨hz, hzx⟩
          obtain ⟨w, hwS', hzw⟩ := hS'cov z hzU'
          exact ⟨w, Finset.mem_insert_of_mem hwS', hzw⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU'
      refine ⟨{x}, ?_, ?_⟩
      · simp
      · intro z hz
        refine ⟨x, Finset.mem_singleton_self x, ?_⟩
        by_contra hzx
        have : z ∈ U' := Finset.mem_sdiff.mpr ⟨hz, hzx⟩
        rw [hU'] at this
        exact Finset.notMem_empty z this

/-- Greedy covering lemma: if every radius-`r` Hamming ball in `Fin n → Bool` has size at least
`2 ^ n / B`, there exists a covering code `S` of size at most `⌊B * n * Real.log 2⌋₊ + 1`. -/
theorem exists_covering_finset_hammingBall {B n r : ℕ} (hB : 0 < B)
    (hvol : 2 ^ n ≤ B * ∑ i ∈ Finset.range (r + 1), n.choose i) :
    ∃ S : Finset (Fin n → Bool),
      S.card ≤ Nat.floor ((B : ℝ) * (n : ℝ) * Real.log 2) + 1 ∧
        ∀ z : Fin n → Bool, ∃ x ∈ S, z ∈ TauCeti.hammingBall x r := by
  have huniv : (Finset.univ : Finset (Fin n → Bool)).Nonempty := Finset.univ_nonempty
  obtain ⟨S, hScard, hScov⟩ :=
    greedy_cover_aux hB hvol (2 ^ n) Finset.univ
      (by simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]) huniv
  have hcardU : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
  rw [hcardU, Real.log_pow, ← mul_assoc] at hScard
  exact ⟨S, hScard, fun z ↦ hScov z (Finset.mem_univ z)⟩

private def extendWord {n m : ℕ} (x₀ : Fin n → Bool) (b : Bool) : Fin m → Bool :=
  fun i ↦ if hi : i.1 < n then x₀ ⟨i.1, hi⟩ else b

private lemma hammingDist_extendWord_sum {n m : ℕ} (hn : n ≤ m) (x₀ : Fin n → Bool)
    (z : Fin m → Bool) :
    hammingDist (extendWord x₀ false) z + hammingDist (extendWord x₀ true) z =
      2 * hammingDist x₀ (fun j : Fin n ↦ z ⟨j.1, j.2.trans_le hn⟩) + (m - n) := by
  let I₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < n
  let I₂ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < n
  have hdecomp : ∀ x : Fin m → Bool,
      hammingDist x z =
        (∑ i ∈ I₁, if x i ≠ z i then (1 : ℕ) else 0) +
          ∑ i ∈ I₂, if x i ≠ z i then (1 : ℕ) else 0 := by
    intro x
    rw [hammingDist, Finset.card_filter]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 < n)
      (fun i ↦ if x i ≠ z i then 1 else 0)).symm
  have hI₁_eq : ∀ b : Bool,
      (∑ i ∈ I₁, if extendWord x₀ b i ≠ z i then (1 : ℕ) else 0) =
        hammingDist x₀ (fun j : Fin n ↦ z ⟨j.1, j.2.trans_le hn⟩) := by
    intro b
    rw [hammingDist, Finset.card_filter]
    symm
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, j.2.trans_le hn⟩) ?_ ?_ ?_ ?_
    · intro j _; simp [I₁, j.2]
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg (Fin.val : Fin m → ℕ) heq)
    · intro i hi
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      simp [extendWord, j.2]
  have hI₂_sum :
      (∑ i ∈ I₂, if extendWord x₀ false i ≠ z i then (1 : ℕ) else 0) +
        (∑ i ∈ I₂, if extendWord x₀ true i ≠ z i then (1 : ℕ) else 0) = I₂.card := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i ∈ I₂,
        (if extendWord x₀ false i ≠ z i then (1 : ℕ) else 0) +
          (if extendWord x₀ true i ≠ z i then (1 : ℕ) else 0) = 1 := by
      intro i hi
      simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [extendWord, hi, ↓reduceDIte]
      cases z i <;> decide
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  have hI₁_card : I₁.card = n := by
    have hbij : (∑ _i ∈ I₁, (1 : ℕ)) = ∑ _j : Fin n, (1 : ℕ) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, j.2.trans_le hn⟩) ?_ ?_ ?_ ?_
      · intro j _; simp [I₁, j.2]
      · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg (Fin.val : Fin m → ℕ) heq)
      · intro i hi
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    simpa [I₁] using hbij
  have hI₂_card : I₂.card = m - n := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ i.1 < n)
    change I₁.card + I₂.card = (Finset.univ : Finset (Fin m)).card at hadd
    rw [Finset.card_univ, Fintype.card_fin, hI₁_card] at hadd
    omega
  rw [hdecomp _, hdecomp _, hI₁_eq false, hI₁_eq true]
  omega

/-- Explicit quadratic upper bound on `(hammingDistGraph m t).maxIndepHittingNum`. -/
theorem exists_isMaxIndepHittingSet_hammingDistGraph_card_le {m t : ℕ} (ht : 1 ≤ t)
    (hm : Even m) (h4t : 4 * t ^ 2 ≤ m) :
    ∃ H : Finset (Fin m → Bool),
      (hammingDistGraph m t).IsMaxIndepTransversal H ∧ (H.card : ℝ) ≤ 624 * (t : ℝ) ^ 2 := by
  obtain ⟨S₀, hS₀_card, hS₀_cov⟩ :=
    exists_covering_finset_hammingBall (B := 112) (n := 4 * t ^ 2) (r := 2 * t ^ 2 - t)
      (by decide) (two_pow_four_mul_sq_le ht)
  let H : Finset (Fin m → Bool) :=
    S₀.image (fun x₀ ↦ extendWord (m := m) x₀ false) ∪
      S₀.image (fun x₀ ↦ extendWord (m := m) x₀ true)
  have h2t2 : 2 * t + 2 ≤ m := by
    have : 2 * t + 2 ≤ 4 * t ^ 2 := by nlinarith
    exact this.trans h4t
  refine ⟨H, ?_, ?_⟩
  · rw [SimpleGraph.isMaxIndepTransversal_iff]
    intro I hI
    obtain ⟨z, rfl⟩ := (maxIndepSets_hammingDistGraph_eq_hammingBalls ht hm h2t2).mp hI
    let z₀ : Fin (4 * t ^ 2) → Bool := fun j ↦ z ⟨j.1, j.2.trans_le h4t⟩
    obtain ⟨x₀, hx₀S, hxz₀⟩ := hS₀_cov z₀
    rw [TauCeti.mem_hammingBall] at hxz₀
    dsimp only [z₀] at hxz₀
    have hsum := hammingDist_extendWord_sum h4t x₀ z
    have ht_le : t ≤ 2 * t ^ 2 := by nlinarith
    obtain ⟨k, hk⟩ := hm
    have hk2 : m / 2 = k := by omega
    have hbound : hammingDist (extendWord (m := m) x₀ false) z +
        hammingDist (extendWord (m := m) x₀ true) z ≤ 2 * (k - t) := by
      have : 2 * hammingDist x₀ (fun j : Fin (4 * t ^ 2) ↦ z ⟨j.1, j.2.trans_le h4t⟩) +
            (m - 4 * t ^ 2) ≤ 2 * (2 * t ^ 2 - t) + (m - 4 * t ^ 2) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 hxz₀) _
      omega
    rw [hk2]
    by_cases hpos : hammingDist (extendWord (m := m) x₀ false) z ≤ k - t
    · refine ⟨extendWord (m := m) x₀ false, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx₀S)
      · rw [TauCeti.mem_hammingBall, hammingDist_comm]
        exact hpos
    · refine ⟨extendWord (m := m) x₀ true, ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₀S)
      · rw [TauCeti.mem_hammingBall, hammingDist_comm]
        omega
  · have hH_card : H.card ≤ 2 * S₀.card := by
      calc H.card
          ≤ (S₀.image (fun x₀ ↦ extendWord (m := m) x₀ false)).card +
              (S₀.image (fun x₀ ↦ extendWord (m := m) x₀ true)).card :=
            Finset.card_union_le _ _
        _ ≤ S₀.card + S₀.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * S₀.card := (two_mul _).symm
    have hH_real : (H.card : ℝ) ≤ 2 * (S₀.card : ℝ) := by exact_mod_cast hH_card
    have hS₀_real : (S₀.card : ℝ) ≤
        ((Nat.floor ((112 : ℝ) * ((4 * t ^ 2 : ℕ) : ℝ) * Real.log 2) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hS₀_card
    have hfloor_le : ((Nat.floor ((112 : ℝ) * ((4 * t ^ 2 : ℕ) : ℝ) * Real.log 2) : ℕ) : ℝ) ≤
        (112 : ℝ) * (4 * (t : ℝ) ^ 2) * Real.log 2 := by
      have hnn : 0 ≤ (112 : ℝ) * ((4 * t ^ 2 : ℕ) : ℝ) * Real.log 2 := by
        have hlog0 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        positivity
      simpa using Nat.floor_le hnn
    have hlog_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    nlinarith

/-- Explicit upper bound `h(G_{m,t}) ≤ 624 * t^2` when `1 ≤ t`, `Even m`, `4 * t^2 ≤ m`. -/
theorem maxIndepHittingNum_hammingDistGraph_upper {m t : ℕ} (ht : 1 ≤ t) (hm : Even m)
    (h4t : 4 * t ^ 2 ≤ m) :
    ((hammingDistGraph m t).maxIndepHittingNum : ℝ) ≤ 624 * (t : ℝ) ^ 2 := by
  obtain ⟨H, hH, hcard⟩ := exists_isMaxIndepHittingSet_hammingDistGraph_card_le ht hm h4t
  have hle : ((hammingDistGraph m t).maxIndepHittingNum : ℝ) ≤ (H.card : ℝ) := by
    exact_mod_cast SimpleGraph.maxIndepHittingNum_le_of_isMaxIndepTransversal hH
  exact hle.trans hcard

/-- Quantitative `Θ(t^2)` bounds for `(hammingDistGraph m t).maxIndepHittingNum`. -/
theorem maxIndepHittingNum_hammingDistGraph_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {m t : ℕ}, 1 ≤ t → Even m → 4 * t ^ 2 ≤ m →
        c₁ * (t : ℝ) ^ 2 ≤ ((hammingDistGraph m t).maxIndepHittingNum : ℝ) ∧
          ((hammingDistGraph m t).maxIndepHittingNum : ℝ) ≤ c₂ * (t : ℝ) ^ 2 := by
  refine ⟨4 / Discrepancy.spencerVecConst ^ 2, 624, ?_, by norm_num, ?_⟩
  · exact div_pos (by norm_num) (sq_pos_of_pos Discrepancy.spencerVecConst_pos)
  · intro m t ht hm h4t
    have h2t : 2 * t ≤ m := (by nlinarith : 2 * t ≤ 4 * t ^ 2).trans h4t
    exact ⟨maxIndepHittingNum_hammingDistGraph_lower ht hm h2t,
      maxIndepHittingNum_hammingDistGraph_upper ht hm h4t⟩

/-- **Theorem `\ref{t13}` (`main.tex:745–752`)**: for every `t ≥ 1` and even `m ≥ 4 * t ^ 2`,
there exists a graph on `2 ^ m` vertices with independence number
`∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i` and `h(G) = Θ(t^2)`. -/
theorem theorem_t13 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {m t : ℕ}, 1 ≤ t → Even m → 4 * t ^ 2 ≤ m →
        ∃ V : Type, ∃ (_ : Fintype V) (G : SimpleGraph V),
          Fintype.card V = 2 ^ m ∧
            G.indepNum = ∑ i ∈ Finset.range (m / 2 - t + 1), m.choose i ∧
              c₁ * (t : ℝ) ^ 2 ≤ (G.maxIndepHittingNum : ℝ) ∧
                (G.maxIndepHittingNum : ℝ) ≤ c₂ * (t : ℝ) ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := maxIndepHittingNum_hammingDistGraph_bounds
  refine ⟨c₁, c₂, hc₁, hc₂, fun {m t} ht hm h4t ↦ ?_⟩
  have h2t : 2 * t ≤ m := (by nlinarith : 2 * t ≤ 4 * t ^ 2).trans h4t
  refine ⟨Fin m → Bool, inferInstance, hammingDistGraph m t, ?_, ?_, hbounds ht hm h4t⟩
  · simp [Fintype.card_bool, Fintype.card_fin]
  · exact indepNum_hammingDistGraph ht hm h2t

end UpperBound

/-! ### 5. Kneser `2t` Remark (`§4`) and Section 5 Chromatic Bounds -/

section ChromaticBounds

/-- Section 4 / Section 5 chromatic lower bound: `2 * t ≤ χ(G_{m,t})` via the Kneser subgraph
`K(m, m / 2 + 1 - t) ↪g G_{m,t}`. -/
theorem two_mul_le_chromaticNumber_hammingDistGraph {m t : ℕ} (ht : 1 ≤ t) (hm : Even m)
    (hmt : 2 * t ≤ m) :
    ((2 * t : ℕ) : ℕ∞) ≤ (hammingDistGraph m t).chromaticNumber := by
  have hmono :
      (SimpleGraph.kneserGraph (Fin m) (m / 2 + 1 - t)).chromaticNumber ≤
        (hammingDistGraph m t).chromaticNumber :=
    SimpleGraph.chromaticNumber_mono_of_hom (kneserGraphEmbHammingDistGraph hm hmt).toHom
  obtain ⟨k, hk⟩ := hm
  have hk2 : m / 2 = k := by omega
  have hkt : t ≤ k := by omega
  have hk1 : 1 ≤ m / 2 + 1 - t := by omega
  have h2k : 2 * (m / 2 + 1 - t) ≤ m := by omega
  have hkne := le_chromaticNumber_kneserGraph_fin hk1 h2k
  have heq : m - 2 * (m / 2 + 1 - t) + 2 = 2 * t := by omega
  rw [heq] at hkne
  exact hkne.trans hmono

/-- Section 4 / Section 5 coloring bound: every hitting set `H` provides a proper coloring of
`G_{m,t}` using the Hamming balls of radius `m / 2 - t` centered at `H`, whence
`χ(G_{m,t}) ≤ h(G_{m,t})`. -/
theorem chromaticNumber_hammingDistGraph_le_maxIndepHittingNum {m t : ℕ} (ht : 1 ≤ t)
    (hm : Even m) (hmt : 2 * t ≤ m) :
    (hammingDistGraph m t).chromaticNumber ≤
      ((hammingDistGraph m t).maxIndepHittingNum : ℕ∞) := by
  obtain ⟨H, hH, hcard⟩ := (hammingDistGraph m t).exists_isMaxIndepTransversal_card_eq
  rw [SimpleGraph.isMaxIndepTransversal_iff] at hH
  have hcov : ∀ y : Fin m → Bool, ∃ h : ↥H, y ∈ TauCeti.hammingBall h.1 (m / 2 - t) := by
    intro y
    obtain ⟨h, hhH, hyh⟩ :=
      hH (TauCeti.hammingBall y (m / 2 - t)) (hammingBall_mem_maxIndepSets ht hm hmt y)
    rw [TauCeti.mem_hammingBall, hammingDist_comm] at hyh
    exact ⟨⟨h, hhH⟩, TauCeti.mem_hammingBall.mpr hyh⟩
  classical
  let col : (hammingDistGraph m t).Coloring ↥H :=
    SimpleGraph.Coloring.mk (fun y ↦ (hcov y).choose) fun {u v} hadj hcol ↦ by
      have hu : u ∈ TauCeti.hammingBall (hcov u).choose.1 (m / 2 - t) := (hcov u).choose_spec
      have hv : v ∈ TauCeti.hammingBall (hcov v).choose.1 (m / 2 - t) := (hcov v).choose_spec
      rw [hcol] at hu
      have hind := hammingBall_isIndepSet hm hmt (hcov v).choose.1
      exact hind hu hv (hadj.ne) hadj
  have hcolorable :
      (hammingDistGraph m t).Colorable (hammingDistGraph m t).maxIndepHittingNum := by
    have hc := col.colorable
    rwa [Fintype.card_coe, hcard] at hc
  exact hcolorable.chromaticNumber_le

/-- Section 4 remark (`main.tex:878–884`): the Kneser coloring argument yields the weaker
`2 * t ≤ h(G_{m,t})` lower bound. -/
theorem two_mul_le_maxIndepHittingNum_hammingDistGraph {m t : ℕ} (ht : 1 ≤ t) (hm : Even m)
    (hmt : 2 * t ≤ m) :
    2 * t ≤ (hammingDistGraph m t).maxIndepHittingNum := by
  have hle : ((2 * t : ℕ) : ℕ∞) ≤ ((hammingDistGraph m t).maxIndepHittingNum : ℕ∞) :=
    (two_mul_le_chromaticNumber_hammingDistGraph ht hm hmt).trans
      (chromaticNumber_hammingDistGraph_le_maxIndepHittingNum ht hm hmt)
  exact_mod_cast hle

/-- Section 5 remark (`main.tex:908–917`): `2 * t ≤ χ(G_{m,t}) ≤ O(t^2)` whenever
`4 * t^2 ≤ m`. -/
theorem chromaticNumber_hammingDistGraph_bounds :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {m t : ℕ}, 1 ≤ t → Even m → 4 * t ^ 2 ≤ m →
        (hammingDistGraph m t).chromaticNumber ≠ ⊤ ∧
          2 * t ≤ (hammingDistGraph m t).chromaticNumber.toNat ∧
            ((hammingDistGraph m t).chromaticNumber.toNat : ℝ) ≤ c₂ * (t : ℝ) ^ 2 := by
  refine ⟨624, by norm_num, fun {m t} ht hm h4t ↦ ?_⟩
  have h2t : 2 * t ≤ m := (by nlinarith : 2 * t ≤ 4 * t ^ 2).trans h4t
  have hlo := two_mul_le_chromaticNumber_hammingDistGraph ht hm h2t
  have hhi := chromaticNumber_hammingDistGraph_le_maxIndepHittingNum ht hm h2t
  have htop : (hammingDistGraph m t).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hhi
  have htoNat_le : (hammingDistGraph m t).chromaticNumber.toNat ≤
      (hammingDistGraph m t).maxIndepHittingNum := by
    have hcoe : (((hammingDistGraph m t).chromaticNumber.toNat : ℕ) : ℕ∞) ≤
        ((hammingDistGraph m t).maxIndepHittingNum : ℕ∞) := by
      rwa [ENat.natCast_toNat htop]
    exact_mod_cast hcoe
  have htoNat_ge : 2 * t ≤ (hammingDistGraph m t).chromaticNumber.toNat := by
    have hcoe : ((2 * t : ℕ) : ℕ∞) ≤
        (((hammingDistGraph m t).chromaticNumber.toNat : ℕ) : ℕ∞) := by
      rwa [ENat.natCast_toNat htop]
    exact_mod_cast hcoe
  have hup := maxIndepHittingNum_hammingDistGraph_upper ht hm h4t
  have htoNat_real : ((hammingDistGraph m t).chromaticNumber.toNat : ℝ) ≤
      ((hammingDistGraph m t).maxIndepHittingNum : ℝ) := by
    exact_mod_cast htoNat_le
  exact ⟨htop, htoNat_ge, htoNat_real.trans hup⟩

end ChromaticBounds

end Papers.arxiv_2208_06858
