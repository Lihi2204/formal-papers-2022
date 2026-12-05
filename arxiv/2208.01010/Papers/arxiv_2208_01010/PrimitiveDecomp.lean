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
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive Semi-Linear Decomposition and `r = 3` Exponential Lower Bound

This module formalizes the `r = 3` exponential semi-linear Ramsey lower-bound warmup (Section 1.2)
and the primitive semi-linear hypergraph decomposition (Section 3.1, Definition 2 and Lemma 9) of
Jin and Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`),
under standard Lean axioms inside `namespace Papers.arxiv_2208_01010`.

## Main declarations

- `threeAPSumLtHypergraph`, `threeAPSumLtHypergraph_isSemiLinearOrder`,
  `threeAPSumLtHypergraph_isSemiLinear`, `cliqueNum_threeAPSumLtHypergraph_le`,
  `cliqueNum_threeAPSumLtHypergraph_le_clog`, `indepNum_threeAPSumLtHypergraph_le`,
  `pow_le_semiAlgRamsey_three_one_one_one`, `exists_exp_le_semiAlgRamsey_three_one_one_one`
- `primitiveSemiLinearHypergraph`, `IsPrimitiveSemiLinearOrder`, `IsPrimitiveSemiLinear`,
  `stackedBlockMatrix`, `blockOfStackedMatrix`, `HasPrimitiveComplexityOrder`,
  `HasPrimitiveComplexity`, `IsPrimitiveWitnessMatrix`
- `semiLinearHypergraph_one_eq_primitive`, `IsSemiLinearOrder.exists_primitiveWitnessMatrix`,
  `IsSemiLinearOrder.hasPrimitiveComplexityOrder`, `IsSemiLinear.hasPrimitiveComplexity`
- `exists_rowInjective_primitiveMatrix_eq`, `exists_rowInjective_stackedWitnessMatrix`,
  `IsPrimitiveWitnessMatrix.exists_rowInjective`,
  `IsSemiLinearOrder.exists_rowInjective_primitiveWitnessMatrix`
- `threeAPSumLtHypergraph_fin4_witness`, `primitiveSemiLinearHypergraph_witnesses`

## Source correspondence

- `main.tex` (line 144): `3`-uniform hypergraph `{x, y, z}` with
  `x + z < 2y`, complexity `(1, 1, 1)`, `ω(H), α(H) ≤ ⌈log₂ N⌉ + 1`, and
  `R_3^{1,1,1}(n) ≥ 2^{Ω(n)}`.
- `main.tex` (lines 159–176): degree-1
  linear polynomial characterization and Boolean-combination reduction (`2m` complexity-`(d, 1)`
  pieces).
- `main.tex` (lines 297–332):
  - Definition 2 (lines 301–304) & stacked witness matrix `M` (line 311):
    `primitiveSemiLinearHypergraph`, `stackedBlockMatrix`, `IsPrimitiveWitnessMatrix`.
  - Positive noise perturbation for row-injectivity (line 306):
    `exists_rowInjective_primitiveMatrix_eq`, `exists_rowInjective_stackedWitnessMatrix`.
  - Lemma 9 (`\label{lemma:primitive}`, lines 313–332): `IsSemiLinear.hasPrimitiveComplexity`
    (with `1 ≤ r` made explicit as in "positive integers `r, d, m`").

## Formalization Notes

None.
-/

public section

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2208_01010

/-! ### 1. Warmup `r = 3` Exponential Lower Bound (`x + z < 2y`) -/

section WarmupLowerBound

/-- The `3`-uniform hypergraph on `Fin N` in which `{x, y, z}` with `x < y < z` is an edge if
and only if `x + z < 2 * y`. -/
def threeAPSumLtHypergraph (N : ℕ) : UniformHypergraph 3 (Fin N) :=
  ⟨(univ.powersetCard 3).attach.filter
      (fun e ↦ (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 0).1 +
          (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 2).1 <
        2 * (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 1).1)
      |>.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨e, he_card⟩, _, rfl⟩
      exact (mem_powersetCard.mp he_card).2⟩

/-- Definitional unfolding of `threeAPSumLtHypergraph N`. -/
lemma threeAPSumLtHypergraph_def (N : ℕ) :
    threeAPSumLtHypergraph N =
      ⟨(univ.powersetCard 3).attach.filter
          (fun e ↦ (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 0).1 +
              (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 2).1 <
            2 * (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 1).1)
          |>.map ⟨Subtype.val, Subtype.val_injective⟩,
        fun _ he ↦ by
          rcases mem_map.mp he with ⟨⟨e, he_card⟩, _, rfl⟩
          exact (mem_powersetCard.mp he_card).2⟩ := by
  rfl

/-- Edge membership characterization for `threeAPSumLtHypergraph N`. -/
@[simp, grind =] lemma mem_threeAPSumLtHypergraph_edges_iff {N : ℕ} {e : Finset (Fin N)} :
    e ∈ (threeAPSumLtHypergraph N).edges ↔
      ∃ he : #e = 3,
        (e.orderEmbOfFin he 0).1 + (e.orderEmbOfFin he 2).1 < 2 * (e.orderEmbOfFin he 1).1 := by
  simp only [threeAPSumLtHypergraph, mem_map, mem_filter, mem_attach,
    Function.Embedding.coeFn_mk, true_and, Subtype.exists]
  constructor
  · rintro ⟨e', he', hlt, rfl⟩
    exact ⟨(mem_powersetCard.mp he').2, hlt⟩
  · rintro ⟨he, hlt⟩
    exact ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩, hlt, rfl⟩

/-- Edge membership in `threeAPSumLtHypergraph N` for a set `e` already known to have size `3`. -/
lemma mem_threeAPSumLtHypergraph_edges_of_card {N : ℕ} {e : Finset (Fin N)} (he : #e = 3) :
    e ∈ (threeAPSumLtHypergraph N).edges ↔
      (e.orderEmbOfFin he 0).1 + (e.orderEmbOfFin he 2).1 < 2 * (e.orderEmbOfFin he 1).1 := by
  rw [mem_threeAPSumLtHypergraph_edges_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

/-- Edge membership in `threeAPSumLtHypergraph N` on the image of a strictly increasing triple. -/
lemma image_mem_threeAPSumLtHypergraph_edges_of_strictMono {N : ℕ} {v : Fin 3 → Fin N}
    (hv : StrictMono v) :
    univ.image v ∈ (threeAPSumLtHypergraph N).edges ↔ (v 0).1 + (v 2).1 < 2 * (v 1).1 := by
  have hcard : #(univ.image v) = 3 := by
    rw [card_image_of_injective univ hv.injective, card_fin]
  rw [mem_threeAPSumLtHypergraph_edges_of_card hcard]
  have hemb : (univ.image v).orderEmbOfFin hcard = v :=
    (orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem v (mem_univ i)) hv).symm
  rw [hemb]

/-- Edge membership in `threeAPSumLtHypergraph N` for ordered triples `x < y < z`. -/
@[grind =] theorem triple_mem_threeAPSumLtHypergraph_edges_iff {N : ℕ} {x y z : Fin N}
    (hxy : x < y) (hyz : y < z) :
    ({x, y, z} : Finset (Fin N)) ∈ (threeAPSumLtHypergraph N).edges ↔
      x.1 + z.1 < 2 * y.1 := by
  let v : Fin 3 → Fin N := ![x, y, z]
  have hv : StrictMono v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v, hxy.trans hyz]
  have himg : univ.image v = ({x, y, z} : Finset (Fin N)) := by
    ext a
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Fin.exists_fin_succ,
      Fin.isValue, IsEmpty.exists_iff, or_false, v]
    tauto
  rw [← himg, image_mem_threeAPSumLtHypergraph_edges_of_strictMono hv]
  rfl

/-- `threeAPSumLtHypergraph N` is order-fixed semi-linear of complexity `(1, 1)`. -/
theorem threeAPSumLtHypergraph_isSemiLinearOrder (N : ℕ) :
    (threeAPSumLtHypergraph N).IsSemiLinearOrder 1 1 := by
  rw [isSemiLinearOrder_iff]
  let P : Fin N → Fin 1 → ℝ := fun v _ ↦ (v.1 : ℝ)
  let f : Fin 1 → MvPolynomial (Fin 3 × Fin 1) ℝ :=
    fun _ ↦ MvPolynomial.X (0, 0) + MvPolynomial.X (2, 0) - C 2 * MvPolynomial.X (1, 0)
  let Φ : (Fin 1 → SignType) → Bool := fun s ↦ decide (s 0 = -1)
  refine ⟨P, f, Φ, fun _ ↦ ?_, ?_⟩
  · have hd0 : (MvPolynomial.X (0, 0) : MvPolynomial (Fin 3 × Fin 1) ℝ).totalDegree ≤ 1 :=
      (totalDegree_X _).le
    have hd1 : (C 2 * MvPolynomial.X (1, 0) : MvPolynomial (Fin 3 × Fin 1) ℝ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    have hd2 : (MvPolynomial.X (2, 0) : MvPolynomial (Fin 3 × Fin 1) ℝ).totalDegree ≤ 1 :=
      (totalDegree_X _).le
    exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hd0 hd2)) hd1)
  · ext e
    by_cases he : #e = 3
    · rw [mem_threeAPSumLtHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
      dsimp only [Φ]
      rw [decide_eq_true_eq, semiAlgSignVec_apply, _root_.sign_eq_neg_one_iff]
      have heval : semiAlgEval P (f 0) (e.orderEmbOfFin he) =
          ((e.orderEmbOfFin he 0).1 : ℝ) + ((e.orderEmbOfFin he 2).1 : ℝ) -
            2 * ((e.orderEmbOfFin he 1).1 : ℝ) := by
        rw [semiAlgEval_def]
        dsimp only [P, f]
        simp only [map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [heval, sub_neg]
      norm_cast
    · simp [he]

/-- `threeAPSumLtHypergraph N` is semi-linear of complexity `(1, 1)` (hence semi-algebraic of
complexity `(1, 1, 1)`). -/
theorem threeAPSumLtHypergraph_isSemiLinear (N : ℕ) :
    (threeAPSumLtHypergraph N).IsSemiLinear 1 1 :=
  isSemiLinear_iff.mpr
    (isSemiLinearOrder_iff.mp (threeAPSumLtHypergraph_isSemiLinearOrder N)).isSemiAlg

private lemma two_pow_le_sub_add_one_of_isClique {N : ℕ} {C : Finset (Fin N)}
    (hC : (threeAPSumLtHypergraph N).IsClique C) (hC2 : 2 ≤ #C) :
    ∀ (k : ℕ), k ≤ #C - 2 →
      2 ^ (k + 1) ≤
        (C.orderEmbOfFin rfl ⟨#C - 1, by omega⟩).1 -
          (C.orderEmbOfFin rfl ⟨#C - 2 - k, by omega⟩).1 + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hlt : C.orderEmbOfFin rfl ⟨#C - 2, by omega⟩ <
        C.orderEmbOfFin rfl ⟨#C - 1, by omega⟩ :=
      (C.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hval : (C.orderEmbOfFin rfl ⟨#C - 2, by omega⟩).1 <
        (C.orderEmbOfFin rfl ⟨#C - 1, by omega⟩).1 := hlt
    have heq : (⟨#C - 2 - 0, by omega⟩ : Fin #C) = ⟨#C - 2, by omega⟩ :=
      Fin.ext (Nat.sub_zero _)
    rw [heq]
    omega
  | succ k ih =>
    intro hk
    have hk' : k ≤ #C - 2 := by omega
    have hprev := ih hk'
    let a := C.orderEmbOfFin rfl
    let i : Fin (#C) := ⟨#C - 3 - k, by omega⟩
    let j : Fin (#C) := ⟨#C - 2 - k, by omega⟩
    let l : Fin (#C) := ⟨#C - 1, by omega⟩
    have hij : a i < a j := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hjl : a j < a l := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hsub : ({a i, a j, a l} : Finset (Fin N)) ⊆ C := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact orderEmbOfFin_mem C rfl _
    have hcard : #({a i, a j, a l} : Finset (Fin N)) = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · exact mem_singleton.not.mpr hjl.ne
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hij.ne, (hij.trans hjl).ne⟩
    have hedge : ({a i, a j, a l} : Finset (Fin N)) ∈ (threeAPSumLtHypergraph N).edges :=
      hC hcard hsub
    rw [triple_mem_threeAPSumLtHypergraph_edges_iff hij hjl] at hedge
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    have hi_eq : (⟨#C - 2 - (k + 1), by omega⟩ : Fin #C) = i := Fin.ext (by dsimp [i]; omega)
    dsimp only [a, j, l] at hedge hjl
    have hlt_jl : (C.orderEmbOfFin rfl ⟨#C - 2 - k, by omega⟩).1 <
        (C.orderEmbOfFin rfl ⟨#C - 1, by omega⟩).1 := hjl
    rw [hi_eq, hpow]
    omega

/-- Upper bound `ω(threeAPSumLtHypergraph N) ≤ Nat.log 2 N + 1`. -/
theorem cliqueNum_threeAPSumLtHypergraph_le (N : ℕ) :
    (threeAPSumLtHypergraph N).cliqueNum ≤ Nat.log 2 N + 1 := by
  refine cliqueNum_le_iff.mpr fun C hC ↦ ?_
  by_cases hC2 : #C ≤ 1
  · omega
  · have hCge : 2 ≤ #C := by omega
    have hbound := two_pow_le_sub_add_one_of_isClique hC hCge (#C - 2) le_rfl
    have hlast : (C.orderEmbOfFin rfl ⟨#C - 1, by omega⟩).1 < N :=
      (C.orderEmbOfFin rfl ⟨#C - 1, by omega⟩).2
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlast
    have hpow : 2 ^ (#C - 1) ≤ N := by
      rw [show #C - 1 = (#C - 2) + 1 by omega]
      omega
    have hlog : #C - 1 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by omega) hNpos.ne').mpr hpow
    omega

/-- Upper bound `ω(threeAPSumLtHypergraph N) ≤ Nat.clog 2 N + 1`. -/
theorem cliqueNum_threeAPSumLtHypergraph_le_clog (N : ℕ) :
    (threeAPSumLtHypergraph N).cliqueNum ≤ Nat.clog 2 N + 1 :=
  (cliqueNum_threeAPSumLtHypergraph_le N).trans (Nat.add_le_add_right (Nat.log_le_clog 2 N) 1)

private lemma two_pow_le_sub_of_isStrongIndep {N : ℕ} {I : Finset (Fin N)}
    (hI : (threeAPSumLtHypergraph N).IsStrongIndep I) (hI2 : 2 ≤ #I) :
    ∀ (k : ℕ) (_hk1 : 1 ≤ k) (hk2 : k ≤ #I - 1),
      2 ^ (k - 1) ≤
        (I.orderEmbOfFin rfl ⟨k, by omega⟩).1 - (I.orderEmbOfFin rfl ⟨0, by omega⟩).1 := by
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hlt : I.orderEmbOfFin rfl ⟨0, by omega⟩ < I.orderEmbOfFin rfl ⟨1, by omega⟩ :=
        (I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hval : (I.orderEmbOfFin rfl ⟨0, by omega⟩).1 <
          (I.orderEmbOfFin rfl ⟨1, by omega⟩).1 := hlt
      have heq : (⟨0 + 1, by omega⟩ : Fin #I) = ⟨1, by omega⟩ := rfl
      rw [heq]
      simp only [Nat.add_sub_cancel, pow_zero]
      omega
    · have hk1' : 1 ≤ k := by omega
      have hk2' : k ≤ #I - 1 := by omega
      have hprev := ih hk1' hk2'
      let a := I.orderEmbOfFin rfl
      let z : Fin (#I) := ⟨0, by omega⟩
      let x : Fin (#I) := ⟨k, by omega⟩
      let y : Fin (#I) := ⟨k + 1, by omega⟩
      have hzx : a z < a x := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hxy : a x < a y := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hsub : ({a z, a x, a y} : Finset (Fin N)) ⊆ I := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact orderEmbOfFin_mem I rfl _
      have hnot : ({a z, a x, a y} : Finset (Fin N)) ∉ (threeAPSumLtHypergraph N).edges := by
        intro hm
        exact isStrongIndep_iff.mp hI _ hm hsub
      rw [triple_mem_threeAPSumLtHypergraph_edges_iff hzx hxy] at hnot
      have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        rw [Nat.add_sub_cancel, show k = (k - 1) + 1 by omega, pow_succ']
        rw [show k - 1 + 1 - 1 = k - 1 by omega]
      dsimp only [a, z, x, y] at hnot hzx hxy
      have hlt0 : (I.orderEmbOfFin rfl ⟨0, by omega⟩).1 <
          (I.orderEmbOfFin rfl ⟨k, by omega⟩).1 := hzx
      have hlt1 : (I.orderEmbOfFin rfl ⟨k, by omega⟩).1 <
          (I.orderEmbOfFin rfl ⟨k + 1, by omega⟩).1 := hxy
      rw [hpow]
      omega

/-- Upper bound `α(threeAPSumLtHypergraph N) ≤ Nat.clog 2 N + 1`. -/
theorem indepNum_threeAPSumLtHypergraph_le (N : ℕ) :
    (threeAPSumLtHypergraph N).indepNum ≤ Nat.clog 2 N + 1 := by
  refine indepNum_le_iff.mpr fun I hI ↦ ?_
  by_cases hI2 : #I ≤ 1
  · omega
  · have hIge : 2 ≤ #I := by omega
    have hbound := two_pow_le_sub_of_isStrongIndep hI hIge (#I - 1) (by omega) le_rfl
    have hlast : (I.orderEmbOfFin rfl ⟨#I - 1, by omega⟩).1 < N :=
      (I.orderEmbOfFin rfl ⟨#I - 1, by omega⟩).2
    have hpow_lt : 2 ^ (#I - 2) < N := by
      rw [show #I - 2 = #I - 1 - 1 by omega]
      omega
    have hclog : #I - 2 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by omega)).mpr hpow_lt
    omega

/-- Quantitative exponential lower bound `2 ^ (n - 2) + 1 ≤ R_3^{1,1,1}(n, n)` for `n ≥ 2`. -/
theorem pow_le_semiAlgRamsey_three_one_one_one {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) + 1 ≤ semiAlgRamsey 3 1 1 1 n n := by
  let N := 2 ^ (n - 2)
  have hlt : N < semiAlgRamsey 3 1 1 1 n n := by
    rw [lt_semiAlgRamsey_iff]
    refine ⟨threeAPSumLtHypergraph N, threeAPSumLtHypergraph_isSemiLinear N, ?_, ?_⟩
    · have hcl := cliqueNum_threeAPSumLtHypergraph_le_clog N
      have hclog : Nat.clog 2 N = n - 2 := by
        dsimp [N]
        exact Nat.clog_pow 2 (n - 2) (by omega)
      omega
    · have hin := indepNum_threeAPSumLtHypergraph_le N
      have hclog : Nat.clog 2 N = n - 2 := by
        dsimp [N]
        exact Nat.clog_pow 2 (n - 2) (by omega)
      omega
  exact hlt

/-- Asymptotic exponential lower bound `R_3^{1,1,1}(n, n) ≥ 2 ^ (c * n)` for `n ≥ 2`. -/
theorem exists_exp_le_semiAlgRamsey_three_one_one_one :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      (2 : ℝ) ^ (c * (n : ℝ)) ≤ (semiAlgRamsey 3 1 1 1 n n : ℝ) := by
  refine ⟨1 / 3, by norm_num, fun n hn ↦ ?_⟩
  have hnat := pow_le_semiAlgRamsey_three_one_one_one hn
  have hreal : ((2 ^ (n - 2) + 1 : ℕ) : ℝ) ≤ (semiAlgRamsey 3 1 1 1 n n : ℝ) := by
    exact_mod_cast hnat
  by_cases hn2 : n = 2
  · subst hn2
    have hpow : (2 : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ ((2 ^ (2 - 2) + 1 : ℕ) : ℝ) := by norm_num
    exact (hpow.trans h2).trans hreal
  · have hn3 : 3 ≤ n := by omega
    have hexp : (1 / 3 : ℝ) * (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
      have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      linarith
    have hpow : (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ ((n - 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hcast : (2 : ℝ) ^ ((n - 2 : ℕ) : ℝ) ≤ ((2 ^ (n - 2) + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      push_cast
      linarith
    exact (hpow.trans hcast).trans hreal

end WarmupLowerBound

/-! ### 2. Primitive Semi-Linear Hypergraphs and Stacked Witness Matrices (Definition 2) -/

section PrimitiveDefs

variable {r k d : ℕ} {U V W : Type*}

/-- The **primitive semi-linear `r`-uniform hypergraph** on a finite linearly ordered vertex type
`V` witnessed by a matrix `P : Matrix (Fin r) V ℝ`: for `q_0 < ... < q_{r-1}`, `{q_0, ..., q_{r-1}}`
is an edge if and only if `∑ i : Fin r, P i (q_i) < 0`. -/
noncomputable def primitiveSemiLinearHypergraph [Fintype V] [LinearOrder V]
    (P : Matrix (Fin r) V ℝ) : UniformHypergraph r V :=
  ⟨(univ.powersetCard r).attach.filter
      (fun e ↦ (∑ i : Fin r, P i (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 i)) < 0)
      |>.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨e, he_card⟩, _, rfl⟩
      exact (mem_powersetCard.mp he_card).2⟩

/-- Definitional unfolding of `primitiveSemiLinearHypergraph P`. -/
lemma primitiveSemiLinearHypergraph_def [Fintype V] [LinearOrder V]
    (P : Matrix (Fin r) V ℝ) :
    primitiveSemiLinearHypergraph P =
      ⟨(univ.powersetCard r).attach.filter
          (fun e ↦ (∑ i : Fin r, P i (e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 i)) < 0)
          |>.map ⟨Subtype.val, Subtype.val_injective⟩,
        fun _ he ↦ by
          rcases mem_map.mp he with ⟨⟨e, he_card⟩, _, rfl⟩
          exact (mem_powersetCard.mp he_card).2⟩ := by
  rfl

/-- Edge membership characterization for `primitiveSemiLinearHypergraph P`. -/
@[simp, grind =] lemma mem_primitiveSemiLinearHypergraph_edges_iff [Fintype V] [LinearOrder V]
    {P : Matrix (Fin r) V ℝ} {e : Finset V} :
    e ∈ (primitiveSemiLinearHypergraph P).edges ↔
      ∃ he : #e = r, ∑ i : Fin r, P i (e.orderEmbOfFin he i) < 0 := by
  classical
  simp only [primitiveSemiLinearHypergraph, mem_map, mem_filter, mem_attach,
    Function.Embedding.coeFn_mk, true_and, Subtype.exists]
  constructor
  · rintro ⟨e', he', hsum, rfl⟩
    exact ⟨(mem_powersetCard.mp he').2, hsum⟩
  · rintro ⟨he, hsum⟩
    exact ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩, hsum, rfl⟩

/-- Edge membership in `primitiveSemiLinearHypergraph P` when `#e = r` is given. -/
lemma mem_primitiveSemiLinearHypergraph_edges_of_card [Fintype V] [LinearOrder V]
    {P : Matrix (Fin r) V ℝ} {e : Finset V} (he : #e = r) :
    e ∈ (primitiveSemiLinearHypergraph P).edges ↔
      ∑ i : Fin r, P i (e.orderEmbOfFin he i) < 0 := by
  rw [mem_primitiveSemiLinearHypergraph_edges_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

/-- Edge membership in `primitiveSemiLinearHypergraph P` on the image of a strictly monotone
tuple `v : Fin r → V`. -/
@[grind =] lemma image_mem_primitiveSemiLinearHypergraph_edges_of_strictMono
    [Fintype V] [LinearOrder V] {P : Matrix (Fin r) V ℝ} {v : Fin r → V} (hv : StrictMono v) :
    univ.image v ∈ (primitiveSemiLinearHypergraph P).edges ↔ ∑ i : Fin r, P i (v i) < 0 := by
  have hcard : #(univ.image v) = r := by
    rw [card_image_of_injective univ hv.injective, card_fin]
  rw [mem_primitiveSemiLinearHypergraph_edges_of_card hcard]
  have hemb : (univ.image v).orderEmbOfFin hcard = v :=
    (orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem v (mem_univ i)) hv).symm
  rw [hemb]

/-- Restricting the columns of `P` along a strictly monotone map `ι : U → V` pulls back edges of
`primitiveSemiLinearHypergraph P`. -/
theorem mem_primitiveSemiLinearHypergraph_submatrix_iff [Fintype U] [LinearOrder U]
    [Fintype V] [LinearOrder V] {P : Matrix (Fin r) V ℝ} {ι : U → V} (hι : StrictMono ι)
    (e : Finset U) :
    e ∈ (primitiveSemiLinearHypergraph (P.submatrix id ι)).edges ↔
      e.map ⟨ι, hι.injective⟩ ∈ (primitiveSemiLinearHypergraph P).edges := by
  by_cases he : #e = r
  · have hmap : #(e.map ⟨ι, hι.injective⟩) = r := by simpa using he
    rw [mem_primitiveSemiLinearHypergraph_edges_of_card he,
      mem_primitiveSemiLinearHypergraph_edges_of_card hmap]
    have hord := orderEmbOfFin_map_of_strictMono hι e he
    refine iff_of_eq (congrArg (· < 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
    simp only [Matrix.submatrix_apply, id_eq]
    exact congrArg (P i) (congrFun hord i).symm
  · simp [he]

/-- Column submatrix extraction yields an induced embedding of primitive semi-linear
hypergraphs. -/
theorem isInducedEmbed_primitiveSemiLinearHypergraph_submatrix [Fintype U] [LinearOrder U]
    [Fintype V] [LinearOrder V] (P : Matrix (Fin r) V ℝ) {ι : U → V} (hι : StrictMono ι) :
    (primitiveSemiLinearHypergraph (P.submatrix id ι)).IsInducedEmbed
      (primitiveSemiLinearHypergraph P) ι := by
  rw [isInducedEmbed_iff]
  refine ⟨hι.injective, fun {e} _ ↦ ?_⟩
  have h := mem_primitiveSemiLinearHypergraph_submatrix_iff (P := P) hι e
  rw [Finset.map_eq_image] at h
  exact h

/-- Every primitive semi-linear hypergraph `primitiveSemiLinearHypergraph P` is order-fixed
semi-linear of complexity `(r, 1)`. -/
theorem primitiveSemiLinearHypergraph_isSemiLinearOrder [Fintype V] [LinearOrder V]
    (P : Matrix (Fin r) V ℝ) :
    (primitiveSemiLinearHypergraph P).IsSemiLinearOrder r 1 := by
  rw [isSemiLinearOrder_iff]
  let Q : V → Fin r → ℝ := fun v i ↦ P i v
  let f : Fin 1 → MvPolynomial (Fin r × Fin r) ℝ :=
    fun _ ↦ ∑ i : Fin r, MvPolynomial.X (i, i)
  let Φ : (Fin 1 → SignType) → Bool := fun s ↦ decide (s 0 = -1)
  refine ⟨Q, f, Φ, fun _ ↦ ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X (i, i)).le
  · ext e
    by_cases he : #e = r
    · rw [mem_primitiveSemiLinearHypergraph_edges_of_card he,
        mem_semiAlgHypergraph_edges_of_card he]
      dsimp only [Φ]
      rw [decide_eq_true_eq, semiAlgSignVec_apply, _root_.sign_eq_neg_one_iff]
      have heval : semiAlgEval Q (f 0) (e.orderEmbOfFin he) =
          ∑ i : Fin r, P i (e.orderEmbOfFin he i) := by
        rw [semiAlgEval_def]
        dsimp only [f]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.eval_X]
      rw [heval]
    · simp [he]

/-- An `r`-uniform hypergraph `H` on a finite linearly ordered vertex type `V` is **primitive
semi-linear** with respect to the given order if `H = primitiveSemiLinearHypergraph P` for some
matrix `P : Matrix (Fin r) V ℝ`. -/
def IsPrimitiveSemiLinearOrder [Fintype V] [LinearOrder V] (H : UniformHypergraph r V) : Prop :=
  ∃ P : Matrix (Fin r) V ℝ, H = primitiveSemiLinearHypergraph P

/-- Definitional unfolding of `IsPrimitiveSemiLinearOrder H`. -/
lemma isPrimitiveSemiLinearOrder_def [Fintype V] [LinearOrder V] (H : UniformHypergraph r V) :
    IsPrimitiveSemiLinearOrder H =
      (∃ P : Matrix (Fin r) V ℝ, H = primitiveSemiLinearHypergraph P) := by
  rfl

/-- Characterization of `IsPrimitiveSemiLinearOrder H`. -/
@[simp, grind =] lemma isPrimitiveSemiLinearOrder_iff [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} :
    IsPrimitiveSemiLinearOrder H ↔
      ∃ P : Matrix (Fin r) V ℝ, H = primitiveSemiLinearHypergraph P :=
  Iff.rfl

/-- An `r`-uniform hypergraph `H` on an arbitrary finite vertex type `W` is **primitive
semi-linear** if some bijection `σ : W ≃ Fin (Fintype.card W)` makes `H.mapEquiv σ` primitive
semi-linear with respect to the standard linear order on `Fin (Fintype.card W)`. -/
def IsPrimitiveSemiLinear [Fintype W] (H : UniformHypergraph r W) : Prop :=
  ∃ σ : W ≃ Fin (Fintype.card W), IsPrimitiveSemiLinearOrder (H.mapEquiv σ)

/-- Definitional unfolding of `IsPrimitiveSemiLinear H`. -/
lemma isPrimitiveSemiLinear_def [Fintype W] (H : UniformHypergraph r W) :
    IsPrimitiveSemiLinear H =
      (∃ σ : W ≃ Fin (Fintype.card W), IsPrimitiveSemiLinearOrder (H.mapEquiv σ)) := by
  rfl

/-- Characterization of `IsPrimitiveSemiLinear H`. -/
@[simp, grind =] lemma isPrimitiveSemiLinear_iff [Fintype W] {H : UniformHypergraph r W} :
    IsPrimitiveSemiLinear H ↔
      ∃ σ : W ≃ Fin (Fintype.card W), IsPrimitiveSemiLinearOrder (H.mapEquiv σ) :=
  Iff.rfl

/-- Pushing forward a primitive semi-linear hypergraph along an order isomorphism `e.symm`
corresponds to pulling back the columns of its witness matrix along `e`. -/
theorem primitiveSemiLinearHypergraph_mapEquiv_symm [Fintype U] [LinearOrder U]
    [Fintype V] [LinearOrder V] (P : Matrix (Fin r) V ℝ) (e : U ≃o V) :
    (primitiveSemiLinearHypergraph P).mapEquiv e.symm.toEquiv =
      primitiveSemiLinearHypergraph (P.submatrix id e) := by
  ext S
  by_cases hS : #S = r
  · have hmap : #(S.map e.toEquiv.toEmbedding) = r := by simpa using hS
    have heq : S.map e.symm.toEquiv.symm.toEmbedding = S.map e.toEquiv.toEmbedding := rfl
    rw [mem_mapEquiv_edges_iff, heq, mem_primitiveSemiLinearHypergraph_edges_of_card hmap,
      mem_primitiveSemiLinearHypergraph_edges_of_card hS]
    have hord : ((S.map e.toEquiv.toEmbedding).orderEmbOfFin hmap :
        Fin r → V) = e ∘ S.orderEmbOfFin hS :=
      orderEmbOfFin_map_of_strictMono e.strictMono S hS
    refine iff_of_eq (congrArg (· < 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
    have hi := congrFun hord i
    simp only [Function.comp_apply] at hi
    rw [hi, Matrix.submatrix_apply, id_eq]
  · simp [hS]

/-- Order-fixed primitive semi-linearity implies unordered primitive semi-linearity. -/
theorem IsPrimitiveSemiLinearOrder.isPrimitiveSemiLinear [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} (h : IsPrimitiveSemiLinearOrder H) :
    IsPrimitiveSemiLinear H := by
  rcases h with ⟨P, rfl⟩
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  exact ⟨e.symm.toEquiv, P.submatrix id e, primitiveSemiLinearHypergraph_mapEquiv_symm P e⟩

/-- Stack `k` block matrices `B : Fin k → Matrix (Fin r) V ℝ` vertically into a single matrix
`Matrix (Fin (k * r)) V ℝ` sending `(j * r + i, q)` to `B j i q`. -/
def stackedBlockMatrix (B : Fin k → Matrix (Fin r) V ℝ) : Matrix (Fin (k * r)) V ℝ :=
  Matrix.of fun (row : Fin (k * r)) (q : V) ↦
    have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt row.2)
    have hrow : row.1 < r * k := by simpa [Nat.mul_comm] using row.2
    B ⟨row.1 / r, Nat.div_lt_of_lt_mul hrow⟩ ⟨row.1 % r, Nat.mod_lt row.1 hr⟩ q

/-- Definitional unfolding of `stackedBlockMatrix B`. -/
lemma stackedBlockMatrix_def (B : Fin k → Matrix (Fin r) V ℝ) :
    stackedBlockMatrix B = Matrix.of fun (row : Fin (k * r)) (q : V) ↦
      have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt row.2)
      have hrow : row.1 < r * k := by simpa [Nat.mul_comm] using row.2
      B ⟨row.1 / r, Nat.div_lt_of_lt_mul hrow⟩ ⟨row.1 % r, Nat.mod_lt row.1 hr⟩ q := by
  rfl

/-- Extract the `j`-th `r × V` block of a stacked matrix `M : Matrix (Fin (k * r)) V ℝ`. -/
def blockOfStackedMatrix (M : Matrix (Fin (k * r)) V ℝ) (j : Fin k) : Matrix (Fin r) V ℝ :=
  Matrix.of fun i q ↦ M ⟨j.1 * r + i.1, by nlinarith [j.2, i.2]⟩ q

/-- Definitional unfolding of `blockOfStackedMatrix M j`. -/
lemma blockOfStackedMatrix_def (M : Matrix (Fin (k * r)) V ℝ) (j : Fin k) :
    blockOfStackedMatrix M j =
      Matrix.of fun i q ↦ M ⟨j.1 * r + i.1, by nlinarith [j.2, i.2]⟩ q := by
  rfl

/-- Entry lookup in `blockOfStackedMatrix M j`. -/
@[simp, grind =] lemma blockOfStackedMatrix_apply (M : Matrix (Fin (k * r)) V ℝ)
    (j : Fin k) (i : Fin r) (q : V) :
    blockOfStackedMatrix M j i q = M ⟨j.1 * r + i.1, by nlinarith [j.2, i.2]⟩ q := by
  rfl

/-- Entry lookup in `stackedBlockMatrix B` at row index `j * r + i`. -/
@[simp, grind =] lemma stackedBlockMatrix_apply (B : Fin k → Matrix (Fin r) V ℝ)
    (j : Fin k) (i : Fin r) (q : V) :
    stackedBlockMatrix B ⟨j.1 * r + i.1, by nlinarith [j.2, i.2]⟩ q = B j i q := by
  have hr : 0 < r := Nat.zero_lt_of_lt i.2
  have hdiv : (j.1 * r + i.1) / r = j.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hmod : (j.1 * r + i.1) % r = i.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  simp only [stackedBlockMatrix, Matrix.of_apply]
  congr 1 <;> exact Fin.ext (by assumption)

/-- Extracting the `j`-th block of `stackedBlockMatrix B` recovers `B j`. -/
@[simp, grind =] lemma blockOfStackedMatrix_stackedBlockMatrix
    (B : Fin k → Matrix (Fin r) V ℝ) (j : Fin k) :
    blockOfStackedMatrix (stackedBlockMatrix B) j = B j := by
  ext i q
  rw [blockOfStackedMatrix_apply, stackedBlockMatrix_apply]

/-- Re-stacking all blocks of `M : Matrix (Fin (k * r)) V ℝ` recovers `M`. -/
@[simp, grind =] lemma stackedBlockMatrix_blockOfStackedMatrix
    (M : Matrix (Fin (k * r)) V ℝ) :
    stackedBlockMatrix (blockOfStackedMatrix M) = M := by
  ext row q
  have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt row.2)
  have hdiv : row.1 / r * r + row.1 % r = row.1 := by
    rw [mul_comm, Nat.div_add_mod]
  simp only [stackedBlockMatrix, Matrix.of_apply, blockOfStackedMatrix_apply]
  exact congrArg (fun idx ↦ M idx q) (Fin.ext hdiv)

/-- Column submatrices commute with `stackedBlockMatrix`. -/
lemma stackedBlockMatrix_submatrix_id (B : Fin k → Matrix (Fin r) V ℝ) (ι : U → V) :
    (stackedBlockMatrix B).submatrix id ι = stackedBlockMatrix (fun j ↦ (B j).submatrix id ι) := by
  ext row q
  simp only [Matrix.submatrix_apply, id_eq, stackedBlockMatrix_def, Matrix.of_apply]

/-- Column submatrices commute with `blockOfStackedMatrix`. -/
lemma blockOfStackedMatrix_submatrix_id (M : Matrix (Fin (k * r)) V ℝ) (ι : U → V) (j : Fin k) :
    (blockOfStackedMatrix M j).submatrix id ι = blockOfStackedMatrix (M.submatrix id ι) j := by
  ext i q
  simp only [Matrix.submatrix_apply, id_eq, blockOfStackedMatrix_apply]

/-- An `r`-uniform hypergraph `H` on a finite linearly ordered vertex type `V` has
order-fixed **primitive complexity `k`** if it is a Boolean combination of `k` order-fixed
primitive semi-linear hypergraphs. -/
def HasPrimitiveComplexityOrder [Fintype V] [LinearOrder V] (k : ℕ)
    (H : UniformHypergraph r V) : Prop :=
  ∃ F : Fin k → UniformHypergraph r V, (∀ j, IsPrimitiveSemiLinearOrder (F j)) ∧ H.IsBoolComb F

/-- Definitional unfolding of `HasPrimitiveComplexityOrder k H`. -/
lemma hasPrimitiveComplexityOrder_def [Fintype V] [LinearOrder V] (k : ℕ)
    (H : UniformHypergraph r V) :
    HasPrimitiveComplexityOrder k H =
      (∃ F : Fin k → UniformHypergraph r V,
        (∀ j, IsPrimitiveSemiLinearOrder (F j)) ∧ H.IsBoolComb F) := by
  rfl

/-- Characterization of `HasPrimitiveComplexityOrder k H`. -/
@[simp, grind =] lemma hasPrimitiveComplexityOrder_iff [Fintype V] [LinearOrder V] {k : ℕ}
    {H : UniformHypergraph r V} :
    HasPrimitiveComplexityOrder k H ↔
      ∃ F : Fin k → UniformHypergraph r V,
        (∀ j, IsPrimitiveSemiLinearOrder (F j)) ∧ H.IsBoolComb F :=
  Iff.rfl

/-- An `r`-uniform hypergraph `H` on a finite vertex type `W` has **primitive complexity `k`** if
some vertex enumeration `σ : W ≃ Fin (Fintype.card W)` puts `H.mapEquiv σ` in order-fixed
primitive complexity `k`. -/
def HasPrimitiveComplexity [Fintype W] (k : ℕ) (H : UniformHypergraph r W) : Prop :=
  ∃ σ : W ≃ Fin (Fintype.card W), HasPrimitiveComplexityOrder k (H.mapEquiv σ)

/-- Definitional unfolding of `HasPrimitiveComplexity k H`. -/
lemma hasPrimitiveComplexity_def [Fintype W] (k : ℕ) (H : UniformHypergraph r W) :
    HasPrimitiveComplexity k H =
      (∃ σ : W ≃ Fin (Fintype.card W), HasPrimitiveComplexityOrder k (H.mapEquiv σ)) := by
  rfl

/-- Characterization of `HasPrimitiveComplexity k H`. -/
@[simp, grind =] lemma hasPrimitiveComplexity_iff [Fintype W] {k : ℕ}
    {H : UniformHypergraph r W} :
    HasPrimitiveComplexity k H ↔
      ∃ σ : W ≃ Fin (Fintype.card W), HasPrimitiveComplexityOrder k (H.mapEquiv σ) :=
  Iff.rfl

/-- A stacked matrix `M : Matrix (Fin (k * r)) V ℝ` is a **primitive witness matrix** for `H` if
`H` is a Boolean combination of the `k` primitive semi-linear hypergraphs witnessed by the `k`
blocks of `M`. -/
def IsPrimitiveWitnessMatrix [Fintype V] [LinearOrder V] (M : Matrix (Fin (k * r)) V ℝ)
    (H : UniformHypergraph r V) : Prop :=
  H.IsBoolComb (fun j ↦ primitiveSemiLinearHypergraph (blockOfStackedMatrix M j))

/-- Definitional unfolding of `IsPrimitiveWitnessMatrix M H`. -/
lemma isPrimitiveWitnessMatrix_def [Fintype V] [LinearOrder V] (M : Matrix (Fin (k * r)) V ℝ)
    (H : UniformHypergraph r V) :
    IsPrimitiveWitnessMatrix M H =
      H.IsBoolComb (fun j ↦ primitiveSemiLinearHypergraph (blockOfStackedMatrix M j)) := by
  rfl

/-- Characterization of `IsPrimitiveWitnessMatrix M H`. -/
@[simp, grind =] lemma isPrimitiveWitnessMatrix_iff [Fintype V] [LinearOrder V]
    {M : Matrix (Fin (k * r)) V ℝ} {H : UniformHypergraph r V} :
    IsPrimitiveWitnessMatrix M H ↔
      H.IsBoolComb (fun j ↦ primitiveSemiLinearHypergraph (blockOfStackedMatrix M j)) :=
  Iff.rfl

/-- Equivalence between `HasPrimitiveComplexityOrder k H` and existence of a stacked primitive
witness matrix `M : Matrix (Fin (k * r)) V ℝ`. -/
theorem hasPrimitiveComplexityOrder_iff_exists_witness [Fintype V] [LinearOrder V]
    (k : ℕ) (H : UniformHypergraph r V) :
    HasPrimitiveComplexityOrder k H ↔
      ∃ M : Matrix (Fin (k * r)) V ℝ, IsPrimitiveWitnessMatrix M H := by
  constructor
  · rintro ⟨F, hF, hcomb⟩
    choose B hB using hF
    refine ⟨stackedBlockMatrix B, ?_⟩
    rw [isPrimitiveWitnessMatrix_iff]
    have hfun : (fun j ↦ primitiveSemiLinearHypergraph (blockOfStackedMatrix
        (stackedBlockMatrix B) j)) = F := by
      funext j
      rw [blockOfStackedMatrix_stackedBlockMatrix, ← hB j]
    rwa [hfun]
  · rintro ⟨M, hM⟩
    exact ⟨fun j ↦ primitiveSemiLinearHypergraph (blockOfStackedMatrix M j),
      fun j ↦ ⟨blockOfStackedMatrix M j, rfl⟩, hM⟩

/-- Order-fixed primitive complexity lifts to `HasPrimitiveComplexity`. -/
theorem HasPrimitiveComplexityOrder.hasPrimitiveComplexity [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} (h : HasPrimitiveComplexityOrder k H) :
    HasPrimitiveComplexity k H := by
  rcases h with ⟨F, hF, φ, rfl⟩
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  refine ⟨e.symm.toEquiv, fun j ↦ (F j).mapEquiv e.symm.toEquiv, fun j ↦ ?_, φ,
    mapEquiv_boolCombHypergraph e.symm.toEquiv F φ⟩
  rcases hF j with ⟨P, hFj⟩
  refine ⟨P.submatrix id e, ?_⟩
  dsimp only
  rw [hFj]
  exact primitiveSemiLinearHypergraph_mapEquiv_symm P e

/-- Complementation preserves order-fixed primitive complexity. -/
theorem HasPrimitiveComplexityOrder.compl [Fintype V] [LinearOrder V] [DecidableEq V]
    {H : UniformHypergraph r V} (h : HasPrimitiveComplexityOrder k H) :
    HasPrimitiveComplexityOrder k H.edgeCompl := by
  rcases h with ⟨F, hF, hcomb⟩
  exact ⟨F, hF, hcomb.compl⟩

/-- Monotonicity of `HasPrimitiveComplexityOrder` in the complexity parameter `k`. -/
theorem HasPrimitiveComplexityOrder.mono [Fintype V] [LinearOrder V] {k k' : ℕ} (hk : k ≤ k')
    {H : UniformHypergraph r V} (h : HasPrimitiveComplexityOrder k H) :
    HasPrimitiveComplexityOrder k' H := by
  rcases h with ⟨F, hF, φ, rfl⟩
  by_cases hk0 : k = 0
  · subst hk0
    let F' : Fin k' → UniformHypergraph r V := fun _ ↦ primitiveSemiLinearHypergraph 0
    refine ⟨F', fun _ ↦ ⟨0, rfl⟩, fun _ ↦ φ Fin.elim0, ?_⟩
    ext e
    by_cases he : #e = r
    · simp only [mem_boolCombHypergraph_edges_iff, he, true_and]
      have he0 : (fun ℓ ↦ @decide (e ∈ (F ℓ).edges) (Classical.propDecidable _)) = Fin.elim0 := by
        funext ℓ; exact Fin.elim0 ℓ
      rw [he0]
    · simp [he]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    let emb : Fin k' → Fin k := fun j ↦ if hjk : j.1 < k then ⟨j.1, hjk⟩ else ⟨0, hkpos⟩
    refine ⟨fun j ↦ F (emb j), fun j ↦ hF (emb j),
      fun b ↦ φ (fun i ↦ b ⟨i.1, lt_of_lt_of_le i.2 hk⟩), ?_⟩
    ext e
    by_cases he : #e = r
    · simp only [mem_boolCombHypergraph_edges_iff, he, true_and]
      have heq : (fun i : Fin k ↦ @decide (e ∈ (F (emb ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).edges)
            (Classical.propDecidable _)) =
          (fun i : Fin k ↦ @decide (e ∈ (F i).edges) (Classical.propDecidable _)) := by
        funext i
        have him : emb ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = i := by
          simp only [emb, i.2, ↓reduceDIte]
        rw [him]
      rw [heq]
    · simp [he]

/-- Monotonicity of `HasPrimitiveComplexity` in the complexity parameter `k`. -/
theorem HasPrimitiveComplexity.mono [Fintype W] {k k' : ℕ} (hk : k ≤ k')
    {H : UniformHypergraph r W} (h : HasPrimitiveComplexity k H) :
    HasPrimitiveComplexity k' H :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, hσ.mono hk⟩

end PrimitiveDefs

/-! ### 3. Primitive Decomposition (Lemma 9) and Noise Perturbation -/

section PrimitiveDecompAndNoise

variable {r d m k : ℕ} {V W : Type*}

private lemma finsupp_eq_zero_or_single_one_of_sum_le_one {σ : Type*} (e : σ →₀ ℕ)
    (he : e.sum (fun _ n ↦ n) ≤ 1) :
    e = 0 ∨ ∃ p : σ, e = Finsupp.single p 1 := by
  classical
  by_cases h0 : e = 0
  · exact Or.inl h0
  · obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hp_pos : 1 ≤ e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hsupp : e.support = {p} := by
      ext q
      refine ⟨fun hq ↦ mem_singleton.mpr ?_, fun hq ↦ (mem_singleton.mp hq) ▸ hp⟩
      by_contra hqp
      have hsub : ({p, q} : Finset σ) ⊆ e.support := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hp
        · exact (mem_singleton.mp hx') ▸ hq
      have hq_pos : 1 ≤ e q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      have hsum : e p + e q ≤ e.sum (fun _ n ↦ n) := by
        have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ e x) hsub
        rw [Finset.sum_pair (Ne.symm hqp)] at hle
        exact hle
      omega
    have hep1 : e p = 1 := by
      have heq : e.sum (fun _ n ↦ n) = e p := by
        rw [Finsupp.sum, hsupp, Finset.sum_singleton]
      omega
    refine Or.inr ⟨p, Finsupp.ext fun q ↦ ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [hep1]
    · have hqn : q ∉ e.support := by rw [hsupp, mem_singleton]; exact hqp
      rw [Finsupp.notMem_support_iff.mp hqn, Finsupp.single_eq_of_ne hqp]

private lemma mvPolynomial_eq_const_add_sum_of_totalDegree_le_one {σ : Type*} [Fintype σ]
    (g : MvPolynomial σ ℝ) (hg : g.totalDegree ≤ 1) :
    g = MvPolynomial.C (g.coeff 0) +
      ∑ p : σ, MvPolynomial.C (g.coeff (Finsupp.single p 1)) * MvPolynomial.X p := by
  classical
  ext e
  by_cases hdeg : e.sum (fun _ n ↦ n) ≤ 1
  · rcases finsupp_eq_zero_or_single_one_of_sum_le_one e hdeg with rfl | ⟨q, rfl⟩
    · simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm, Finsupp.single_left_inj one_ne_zero]
  · have hgt : g.totalDegree < e.sum (fun _ n ↦ n) := by omega
    have hnot : e ∉ g.support := fun hm ↦ not_le_of_gt hgt (MvPolynomial.le_totalDegree hm)
    have he0 : (0 : σ →₀ ℕ) ≠ e := by rintro rfl; simp at hdeg
    have hne : ∀ p : σ, Finsupp.single p 1 ≠ e := by
      rintro p rfl
      simp at hdeg
    simp [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.coeff_C, he0,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]

/-- Every single-polynomial semi-linear hypergraph of uniformity `r ≥ 1` (`g < 0`) is primitive
semi-linear. -/
theorem semiLinearHypergraph_one_eq_primitive [Fintype V] [LinearOrder V] (hr : 1 ≤ r)
    (P : V → Fin d → ℝ) {g : MvPolynomial (Fin r × Fin d) ℝ} (hg : g.totalDegree ≤ 1) :
    semiAlgHypergraph P (fun _ : Fin 1 ↦ g) (fun s ↦ decide (s 0 = -1)) =
      primitiveSemiLinearHypergraph
        (Matrix.of fun i v ↦
          (∑ c : Fin d, g.coeff (Finsupp.single (i, c) 1) * P v c) + g.coeff 0 / (r : ℝ)) := by
  let Q : Matrix (Fin r) V ℝ := Matrix.of fun i v ↦
    (∑ c : Fin d, g.coeff (Finsupp.single (i, c) 1) * P v c) + g.coeff 0 / (r : ℝ)
  have hsum : ∀ v : Fin r → V, ∑ i : Fin r, Q i (v i) = semiAlgEval P g v := by
    intro v
    have hdecomp := mvPolynomial_eq_const_add_sum_of_totalDegree_le_one g hg
    have heval : semiAlgEval P g v = g.coeff 0 +
        ∑ i : Fin r, ∑ c : Fin d, g.coeff (Finsupp.single (i, c) 1) * P (v i) c := by
      conv_lhs => rw [hdecomp, semiAlgEval_def]
      simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
        Fintype.sum_prod_type]
    rw [heval]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ∑ i : Fin r, Q i (v i)
        = (∑ i : Fin r, ∑ c : Fin d, g.coeff (Finsupp.single (i, c) 1) * P (v i) c) +
            ∑ _i : Fin r, g.coeff 0 / (r : ℝ) := by
          simp only [Q, Matrix.of_apply, Finset.sum_add_distrib]
      _ = g.coeff 0 +
            ∑ i : Fin r, ∑ c : Fin d, g.coeff (Finsupp.single (i, c) 1) * P (v i) c := by
          rw [Finset.sum_const, card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr0, add_comm]
  ext e
  by_cases he : #e = r
  · rw [mem_semiAlgHypergraph_edges_of_card he, mem_primitiveSemiLinearHypergraph_edges_of_card he,
      decide_eq_true_eq, semiAlgSignVec_apply, _root_.sign_eq_neg_one_iff, hsum]
  · simp [he]

/-- **Primitive decomposition (stacked witness form)**: every order-fixed `r`-uniform (`r ≥ 1`)
semi-linear hypergraph of complexity `(d, m)` admits a stacked primitive witness matrix
`M : Matrix (Fin (2 * m * r)) V ℝ`. -/
theorem IsSemiLinearOrder.exists_primitiveWitnessMatrix [Fintype V] [LinearOrder V] (hr : 1 ≤ r)
    {H : UniformHypergraph r V} (h : H.IsSemiLinearOrder d m) :
    ∃ M : Matrix (Fin (2 * m * r)) V ℝ, IsPrimitiveWitnessMatrix M H := by
  rw [isSemiLinearOrder_iff] at h
  rcases h with ⟨P, f, Φ, hdeg, rfl⟩
  rcases exists_boolComb_strictNeg_of_semiAlgHypergraph P f Φ with ⟨g, φ, hg_deg, _, hEq⟩
  have hg1 : ∀ ℓ, (g ℓ).totalDegree ≤ 1 := fun ℓ ↦
    (hg_deg ℓ).trans (Finset.sup_le fun j _ ↦ hdeg j)
  let B : Fin (2 * m) → Matrix (Fin r) V ℝ := fun ℓ ↦ Matrix.of fun i v ↦
    (∑ c : Fin d, (g ℓ).coeff (Finsupp.single (i, c) 1) * P v c) + (g ℓ).coeff 0 / (r : ℝ)
  refine ⟨stackedBlockMatrix B, isPrimitiveWitnessMatrix_iff.mpr ⟨φ, ?_⟩⟩
  rw [hEq]
  congr 1
  funext ℓ
  rw [blockOfStackedMatrix_stackedBlockMatrix]
  exact semiLinearHypergraph_one_eq_primitive hr P (hg1 ℓ)

/-- **Primitive decomposition (order-fixed form)**: for `r ≥ 1`, every order-fixed semi-linear
hypergraph of complexity `(d, m)` has order-fixed primitive complexity `2 * m`. -/
theorem IsSemiLinearOrder.hasPrimitiveComplexityOrder [Fintype V] [LinearOrder V] (hr : 1 ≤ r)
    {H : UniformHypergraph r V} (h : H.IsSemiLinearOrder d m) :
    HasPrimitiveComplexityOrder (2 * m) H :=
  (hasPrimitiveComplexityOrder_iff_exists_witness (2 * m) H).mpr
    (IsSemiLinearOrder.exists_primitiveWitnessMatrix hr h)

/-- **Primitive decomposition**: for `r ≥ 1`, every semi-linear `r`-uniform hypergraph of
complexity `(d, m)` has primitive complexity `2 * m`. -/
theorem IsSemiLinear.hasPrimitiveComplexity [Fintype W] (hr : 1 ≤ r)
    {H : UniformHypergraph r W} (h : H.IsSemiLinear d m) :
    HasPrimitiveComplexity (2 * m) H := by
  rw [isSemiLinear_iff] at h
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ, IsSemiLinearOrder.hasPrimitiveComplexityOrder hr (isSemiLinearOrder_iff.mpr hσ)⟩

/-- **Noise perturbation for primitive matrices**: any matrix `P : Matrix (Fin r) V ℝ` can be
perturbed by adding strictly positive entries to obtain a row-injective matrix `P'` witnessing the
exact same primitive semi-linear hypergraph. -/
theorem exists_rowInjective_primitiveMatrix_eq [Fintype V] [LinearOrder V]
    (P : Matrix (Fin r) V ℝ) :
    ∃ P' : Matrix (Fin r) V ℝ,
      (∀ i : Fin r, Function.Injective (P' i)) ∧
      (∀ i : Fin r, ∀ q : V, P i q < P' i q) ∧
      primitiveSemiLinearHypergraph P' = primitiveSemiLinearHypergraph P := by
  classical
  let σ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let N := Fintype.card V
  let T₁ : Finset ℝ :=
    ((univ : Finset (Fin r × V × V)).image fun x ↦ |P x.1 x.2.1 - P x.1 x.2.2|).filter (0 < ·)
  let T₂ : Finset ℝ :=
    ((univ : Finset (Fin r → V)).image fun v ↦ -(∑ i : Fin r, P i (v i))).filter (0 < ·)
  let T : Finset ℝ := T₁ ∪ T₂
  let δ : ℝ := if hT : T.Nonempty then T.min' hT else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hT
    · have hm := T.min'_mem hT
      rcases mem_union.mp hm with h1 | h2
      · exact (mem_filter.mp h1).2
      · exact (mem_filter.mp h2).2
    · norm_num
  have hδ_diff : ∀ (i : Fin r) (q₁ q₂ : V), P i q₁ ≠ P i q₂ → δ ≤ |P i q₁ - P i q₂| := by
    intro i q₁ q₂ hne
    have hmem : |P i q₁ - P i q₂| ∈ T := by
      refine mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨⟨i, q₁, q₂⟩, mem_univ _, rfl⟩, ?_⟩)
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    have hT : T.Nonempty := ⟨_, hmem⟩
    dsimp only [δ]
    simp only [hT, ↓reduceDIte]
    exact min'_le _ _ hmem
  have hδ_sum : ∀ v : Fin r → V, ∑ i : Fin r, P i (v i) < 0 → δ ≤ -(∑ i : Fin r, P i (v i)) := by
    intro v hv
    have hmem : -(∑ i : Fin r, P i (v i)) ∈ T := by
      refine mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨v, mem_univ _, rfl⟩, ?_⟩)
      linarith
    have hT : T.Nonempty := ⟨_, hmem⟩
    dsimp only [δ]
    simp only [hT, ↓reduceDIte]
    exact min'_le _ _ hmem
  let denom : ℝ := ((r * N + N + 1 : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := δ / denom
  have hε_pos : 0 < ε := div_pos hδ_pos hdenom_pos
  let P' : Matrix (Fin r) V ℝ := Matrix.of fun i q ↦ P i q + ε * ((σ q).1 + 1 : ℝ)
  have hεN : ε * (N : ℝ) < δ := by
    have hlt : (N : ℝ) < denom := by
      dsimp only [denom]
      have : N < r * N + N + 1 := by omega
      exact_mod_cast this
    calc ε * (N : ℝ) = δ * ((N : ℝ) / denom) := by dsimp only [ε]; ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hdenom_pos).mpr hlt) hδ_pos
      _ = δ := mul_one δ
  have hεrN : ε * ((r * N : ℕ) : ℝ) < δ := by
    have hlt : ((r * N : ℕ) : ℝ) < denom := by
      dsimp only [denom]
      have : r * N < r * N + N + 1 := by omega
      exact_mod_cast this
    calc ε * ((r * N : ℕ) : ℝ) = δ * (((r * N : ℕ) : ℝ) / denom) := by dsimp only [ε]; ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hdenom_pos).mpr hlt) hδ_pos
      _ = δ := mul_one δ
  refine ⟨P', fun i q₁ q₂ heq ↦ ?_, fun i q ↦ ?_, ?_⟩
  · by_contra hne
    have hσne : (σ q₁).1 ≠ (σ q₂).1 := fun h ↦ hne (σ.injective (Fin.ext h))
    have hσdiff : ((σ q₁).1 : ℝ) - ((σ q₂).1 : ℝ) ≠ 0 := by
      intro h0
      have hcast : ((σ q₁).1 : ℝ) = ((σ q₂).1 : ℝ) := sub_eq_zero.mp h0
      exact hσne (by exact_mod_cast hcast)
    simp only [P', Matrix.of_apply] at heq
    by_cases hPeq : P i q₁ = P i q₂
    · rw [hPeq] at heq
      have hdiff : ε * (((σ q₁).1 : ℝ) - ((σ q₂).1 : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with hε0 | h0
      · exact hε_pos.ne' hε0
      · exact hσdiff h0
    · have hgap := hδ_diff i q₁ q₂ hPeq
      have hbound : |((σ q₁).1 : ℝ) - ((σ q₂).1 : ℝ)| ≤ (N : ℝ) := by
        have h1 : ((σ q₁).1 : ℝ) < (N : ℝ) := by exact_mod_cast (σ q₁).2
        have h2 : ((σ q₂).1 : ℝ) < (N : ℝ) := by exact_mod_cast (σ q₂).2
        have h1nn : (0 : ℝ) ≤ ((σ q₁).1 : ℝ) := Nat.cast_nonneg _
        have h2nn : (0 : ℝ) ≤ ((σ q₂).1 : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
      have hsmall : ε * |((σ q₁).1 : ℝ) - ((σ q₂).1 : ℝ)| < δ :=
        (mul_le_mul_of_nonneg_left hbound hε_pos.le).trans_lt hεN
      have heq_sub : P i q₁ - P i q₂ = -(ε * (((σ q₁).1 : ℝ) - ((σ q₂).1 : ℝ))) := by linarith
      have habs : |P i q₁ - P i q₂| = ε * |((σ q₁).1 : ℝ) - ((σ q₂).1 : ℝ)| := by
        rw [heq_sub, abs_neg, abs_mul, abs_of_pos hε_pos]
      linarith
  · simp only [P', Matrix.of_apply]
    have hpos : 0 < ε * (((σ q).1 : ℝ) + 1) := mul_pos hε_pos (by positivity)
    linarith
  · ext e
    by_cases he : #e = r
    · rw [mem_primitiveSemiLinearHypergraph_edges_of_card he,
        mem_primitiveSemiLinearHypergraph_edges_of_card he]
      let v : Fin r → V := e.orderEmbOfFin he
      have hsum_eq : ∑ i : Fin r, P' i (v i) =
          (∑ i : Fin r, P i (v i)) + ε * ∑ i : Fin r, (((σ (v i)).1 : ℝ) + 1) := by
        calc ∑ i : Fin r, P' i (v i)
            = ∑ i : Fin r, (P i (v i) + ε * (((σ (v i)).1 : ℝ) + 1)) := by
              simp only [P', Matrix.of_apply]
          _ = (∑ i : Fin r, P i (v i)) + ∑ i : Fin r, ε * (((σ (v i)).1 : ℝ) + 1) :=
              Finset.sum_add_distrib
          _ = (∑ i : Fin r, P i (v i)) + ε * ∑ i : Fin r, (((σ (v i)).1 : ℝ) + 1) := by
              rw [Finset.mul_sum]
      have hnoise_nonneg : 0 ≤ ∑ i : Fin r, (((σ (v i)).1 : ℝ) + 1) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hnoise_le : ∑ i : Fin r, (((σ (v i)).1 : ℝ) + 1) ≤ ((r * N : ℕ) : ℝ) := by
        calc ∑ i : Fin r, (((σ (v i)).1 : ℝ) + 1)
            ≤ ∑ _i : Fin r, (N : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hi : (σ (v i)).1 + 1 ≤ N := (σ (v i)).2
              exact_mod_cast hi
          _ = ((r * N : ℕ) : ℝ) := by
              rw [Finset.sum_const, card_fin, nsmul_eq_mul, Nat.cast_mul]
      rw [hsum_eq]
      constructor
      · intro hlt
        by_contra hge
        have hnonneg : 0 ≤ ∑ i : Fin r, P i (v i) := not_lt.mp hge
        have hmul_nn : 0 ≤ ε * ∑ i : Fin r, (((σ (v i)).1 : ℝ) + 1) :=
          mul_nonneg hε_pos.le hnoise_nonneg
        linarith
      · intro hlt
        have hgap := hδ_sum v hlt
        have hsmall : ε * ∑ i : Fin r, (((σ (v i)).1 : ℝ) + 1) < δ :=
          (mul_le_mul_of_nonneg_left hnoise_le hε_pos.le).trans_lt hεrN
        linarith
    · simp [he]

/-- **Noise perturbation for stacked witness matrices**: every `M : Matrix (Fin (k * r)) V ℝ` can
be perturbed into a row-injective matrix `M'` whose `k` blocks define the exact same `k` primitive
semi-linear hypergraphs. -/
theorem exists_rowInjective_stackedWitnessMatrix [Fintype V] [LinearOrder V]
    (M : Matrix (Fin (k * r)) V ℝ) :
    ∃ M' : Matrix (Fin (k * r)) V ℝ,
      (∀ row : Fin (k * r), Function.Injective (M' row)) ∧
      (∀ row : Fin (k * r), ∀ q : V, M row q < M' row q) ∧
      ∀ j : Fin k,
        primitiveSemiLinearHypergraph (blockOfStackedMatrix M' j) =
          primitiveSemiLinearHypergraph (blockOfStackedMatrix M j) := by
  have hblock : ∀ j : Fin k, ∃ P' : Matrix (Fin r) V ℝ,
      (∀ i : Fin r, Function.Injective (P' i)) ∧
      (∀ i : Fin r, ∀ q : V, blockOfStackedMatrix M j i q < P' i q) ∧
      primitiveSemiLinearHypergraph P' =
        primitiveSemiLinearHypergraph (blockOfStackedMatrix M j) :=
    fun j ↦ exists_rowInjective_primitiveMatrix_eq (blockOfStackedMatrix M j)
  choose B' hB_inj hB_lt hB_eq using hblock
  let M' : Matrix (Fin (k * r)) V ℝ := stackedBlockMatrix B'
  refine ⟨M', fun row q₁ q₂ heq ↦ ?_, fun row q ↦ ?_, fun j ↦ ?_⟩
  · have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt row.2)
    have hrow : row.1 < r * k := by simpa [Nat.mul_comm] using row.2
    let j : Fin k := ⟨row.1 / r, Nat.div_lt_of_lt_mul hrow⟩
    let i : Fin r := ⟨row.1 % r, Nat.mod_lt row.1 hr⟩
    have hidx : (⟨j.1 * r + i.1, by nlinarith [j.2, i.2]⟩ : Fin (k * r)) = row :=
      Fin.ext (by dsimp [j, i]; rw [mul_comm, Nat.div_add_mod])
    dsimp only [M'] at heq
    rw [← hidx, stackedBlockMatrix_apply, stackedBlockMatrix_apply] at heq
    exact hB_inj j i heq
  · have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt row.2)
    have hrow : row.1 < r * k := by simpa [Nat.mul_comm] using row.2
    let j : Fin k := ⟨row.1 / r, Nat.div_lt_of_lt_mul hrow⟩
    let i : Fin r := ⟨row.1 % r, Nat.mod_lt row.1 hr⟩
    have hidx : (⟨j.1 * r + i.1, by nlinarith [j.2, i.2]⟩ : Fin (k * r)) = row :=
      Fin.ext (by dsimp [j, i]; rw [mul_comm, Nat.div_add_mod])
    have hlt := hB_lt j i q
    rw [blockOfStackedMatrix_apply] at hlt
    dsimp only [M']
    rw [← hidx, stackedBlockMatrix_apply]
    exact hlt
  · dsimp only [M']
    rw [blockOfStackedMatrix_stackedBlockMatrix, hB_eq j]

/-- Any primitive witness matrix `M` for `H` can be replaced by a row-injective primitive witness
matrix `M'` for the same hypergraph `H`. -/
theorem IsPrimitiveWitnessMatrix.exists_rowInjective [Fintype V] [LinearOrder V]
    {M : Matrix (Fin (k * r)) V ℝ} {H : UniformHypergraph r V}
    (hM : IsPrimitiveWitnessMatrix M H) :
    ∃ M' : Matrix (Fin (k * r)) V ℝ,
      (∀ row : Fin (k * r), Function.Injective (M' row)) ∧
      IsPrimitiveWitnessMatrix M' H := by
  obtain ⟨M', hM'_inj, _, hM'_eq⟩ := exists_rowInjective_stackedWitnessMatrix M
  refine ⟨M', hM'_inj, ?_⟩
  rw [isPrimitiveWitnessMatrix_iff] at hM ⊢
  have hfun : (fun j ↦ primitiveSemiLinearHypergraph (blockOfStackedMatrix M' j)) =
      (fun j ↦ primitiveSemiLinearHypergraph (blockOfStackedMatrix M j)) := funext hM'_eq
  rwa [hfun]

/-- Combining primitive decomposition with noise perturbation: for `r ≥ 1`, every order-fixed
semi-linear hypergraph of complexity `(d, m)` has a row-injective primitive witness matrix of size
`(2 * m * r) × V`. -/
theorem IsSemiLinearOrder.exists_rowInjective_primitiveWitnessMatrix [Fintype V] [LinearOrder V]
    (hr : 1 ≤ r) {H : UniformHypergraph r V} (h : H.IsSemiLinearOrder d m) :
    ∃ M : Matrix (Fin (2 * m * r)) V ℝ,
      (∀ row : Fin (2 * m * r), Function.Injective (M row)) ∧
      IsPrimitiveWitnessMatrix M H := by
  obtain ⟨M₀, hM₀⟩ := IsSemiLinearOrder.exists_primitiveWitnessMatrix hr h
  exact hM₀.exists_rowInjective

end PrimitiveDecompAndNoise

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private lemma fin4_triple_cases (e : Finset (Fin 4)) (he : #e = 3) :
    e = ({0, 1, 2} : Finset (Fin 4)) ∨ e = ({0, 1, 3} : Finset (Fin 4)) ∨
      e = ({0, 2, 3} : Finset (Fin 4)) ∨ e = ({1, 2, 3} : Finset (Fin 4)) := by
  have hpow : e ∈ (univ : Finset (Fin 4)).powersetCard 3 := mem_powersetCard.mpr ⟨subset_univ e, he⟩
  revert e
  decide

/-- Concrete `Fin 4` witness for `threeAPSumLtHypergraph 4`: its unique edge is `{0, 2, 3}`, and
both `cliqueNum` and `indepNum` equal `3 = Nat.clog 2 4 + 1`. -/
theorem threeAPSumLtHypergraph_fin4_witness :
    (threeAPSumLtHypergraph 4).edges = ({({0, 2, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))) ∧
      (threeAPSumLtHypergraph 4).cliqueNum = 3 ∧
      (threeAPSumLtHypergraph 4).indepNum = 3 := by
  have hedges : (threeAPSumLtHypergraph 4).edges =
      ({({0, 2, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
    ext e
    rw [mem_singleton]
    constructor
    · intro hm
      rcases fin4_triple_cases e ((threeAPSumLtHypergraph 4).edge_card e hm) with
        rfl | rfl | rfl | rfl
      · exfalso
        rw [triple_mem_threeAPSumLtHypergraph_edges_iff (by decide : (0 : Fin 4) < 1) (by decide)]
          at hm
        omega
      · exfalso
        rw [triple_mem_threeAPSumLtHypergraph_edges_iff (by decide : (0 : Fin 4) < 1) (by decide)]
          at hm
        omega
      · rfl
      · exfalso
        rw [triple_mem_threeAPSumLtHypergraph_edges_iff (by decide : (1 : Fin 4) < 2) (by decide)]
          at hm
        omega
    · rintro rfl
      rw [triple_mem_threeAPSumLtHypergraph_edges_iff (by decide : (0 : Fin 4) < 2) (by decide)]
      decide
  have hcl_ge : 3 ≤ (threeAPSumLtHypergraph 4).cliqueNum := by
    have hcl : (threeAPSumLtHypergraph 4).IsClique ({0, 2, 3} : Finset (Fin 4)) := by
      intro e he heS
      have heq := eq_of_subset_of_card_le heS (by rw [he]; decide)
      rw [heq, hedges, mem_singleton]
    have hle := hcl.card_le_cliqueNum
    simpa using hle
  have hcl_le : (threeAPSumLtHypergraph 4).cliqueNum ≤ 3 :=
    (cliqueNum_threeAPSumLtHypergraph_le 4).trans (by decide)
  have hind_ge : 3 ≤ (threeAPSumLtHypergraph 4).indepNum := by
    have hind : (threeAPSumLtHypergraph 4).IsStrongIndep ({0, 1, 2} : Finset (Fin 4)) := by
      rw [isStrongIndep_iff]
      intro e he heS
      rw [hedges, mem_singleton] at he
      subst he
      exact absurd (heS (by decide : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))) (by decide)
    have hle := hind.card_le_indepNum
    simpa using hle
  have hind_le : (threeAPSumLtHypergraph 4).indepNum ≤ 3 :=
    (indepNum_threeAPSumLtHypergraph_le 4).trans (by decide)
  exact ⟨hedges, le_antisymm hcl_le hcl_ge, le_antisymm hind_le hind_ge⟩

private lemma fin3_pair_cases (e : Finset (Fin 3)) (he : #e = 2) :
    e = ({0, 1} : Finset (Fin 3)) ∨ e = ({0, 2} : Finset (Fin 3)) ∨
      e = ({1, 2} : Finset (Fin 3)) := by
  have hpow : e ∈ (univ : Finset (Fin 3)).powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ e, he⟩
  revert e
  decide

/-- Concrete `2 × 3`, `3 × 4`, and stacked `4 × 3` matrix witnesses for
`primitiveSemiLinearHypergraph`, `threeAPSumLtHypergraph 4`, and `IsPrimitiveWitnessMatrix`. -/
theorem primitiveSemiLinearHypergraph_witnesses :
    ∃ (P₂ : Matrix (Fin 2) (Fin 3) ℝ) (P₃ : Matrix (Fin 3) (Fin 4) ℝ)
        (M : Matrix (Fin (2 * 2)) (Fin 3) ℝ),
      (primitiveSemiLinearHypergraph P₂).edges = {({0, 1} : Finset (Fin 3))} ∧
      primitiveSemiLinearHypergraph P₃ = threeAPSumLtHypergraph 4 ∧
      IsPrimitiveWitnessMatrix M (primitiveSemiLinearHypergraph P₂).edgeCompl ∧
      HasPrimitiveComplexityOrder 2 (primitiveSemiLinearHypergraph P₂).edgeCompl := by
  let P₂ : Matrix (Fin 2) (Fin 3) ℝ := !![-1, 0, 1; -2, 0, 2]
  let P₃ : Matrix (Fin 3) (Fin 4) ℝ := !![0, 1, 2, 3; 0, -2, -4, -6; 0, 1, 2, 3]
  let M : Matrix (Fin (2 * 2)) (Fin 3) ℝ := stackedBlockMatrix ![P₂, P₂]
  have hP₂ : (primitiveSemiLinearHypergraph P₂).edges = {({0, 1} : Finset (Fin 3))} := by
    ext e
    rw [mem_singleton]
    constructor
    · intro hm
      rcases fin3_pair_cases e ((primitiveSemiLinearHypergraph P₂).edge_card e hm) with
        rfl | rfl | rfl
      · rfl
      · exfalso
        have himg : univ.image (![(0 : Fin 3), 2]) = ({0, 2} : Finset (Fin 3)) := by
          ext x; simp [Fin.exists_fin_succ]; tauto
        have hv : StrictMono (![(0 : Fin 3), 2]) := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        rw [← himg, image_mem_primitiveSemiLinearHypergraph_edges_of_strictMono hv] at hm
        simp [P₂] at hm
      · exfalso
        have himg : univ.image (![(1 : Fin 3), 2]) = ({1, 2} : Finset (Fin 3)) := by
          ext x; simp [Fin.exists_fin_succ]; tauto
        have hv : StrictMono (![(1 : Fin 3), 2]) := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        rw [← himg, image_mem_primitiveSemiLinearHypergraph_edges_of_strictMono hv] at hm
        simp [P₂] at hm
        linarith
    · rintro rfl
      have himg : univ.image (![(0 : Fin 3), 1]) = ({0, 1} : Finset (Fin 3)) := by
        ext x; simp [Fin.exists_fin_succ]; tauto
      have hv : StrictMono (![(0 : Fin 3), 1]) := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      rw [← himg, image_mem_primitiveSemiLinearHypergraph_edges_of_strictMono hv]
      simp [P₂]
  have hP₃ : primitiveSemiLinearHypergraph P₃ = threeAPSumLtHypergraph 4 := by
    ext e
    by_cases he : #e = 3
    · rw [mem_primitiveSemiLinearHypergraph_edges_of_card he,
        mem_threeAPSumLtHypergraph_edges_of_card he]
      have h0 : ∀ x : Fin 4, P₃ 0 x = (x.1 : ℝ) := fun x ↦ by fin_cases x <;> norm_num [P₃]
      have h1 : ∀ x : Fin 4, P₃ 1 x = -2 * (x.1 : ℝ) := fun x ↦ by fin_cases x <;> norm_num [P₃]
      have h2 : ∀ x : Fin 4, P₃ 2 x = (x.1 : ℝ) := fun x ↦ by fin_cases x <;> norm_num [P₃]
      rw [Fin.sum_univ_three, h0, h1, h2]
      norm_cast
      omega
    · simp [he]
  have hM : IsPrimitiveWitnessMatrix M (primitiveSemiLinearHypergraph P₂).edgeCompl := by
    rw [isPrimitiveWitnessMatrix_iff]
    refine ⟨fun b ↦ !b 0, ?_⟩
    ext e
    by_cases he : #e = 2
    · rw [mem_edgeCompl_edges_iff, mem_boolCombHypergraph_edges_iff]
      simp only [he, true_and, M, blockOfStackedMatrix_stackedBlockMatrix, Matrix.cons_val_zero,
        Bool.not_eq_true', decide_eq_false_iff_not]
    · simp [he]
  have hcomp : HasPrimitiveComplexityOrder 2 (primitiveSemiLinearHypergraph P₂).edgeCompl :=
    (hasPrimitiveComplexityOrder_iff_exists_witness 2 _).mpr ⟨M, hM⟩
  exact ⟨P₂, P₃, M, hP₂, hP₃, hM, hcomp⟩

end Witnesses

end Papers.arxiv_2208_01010
