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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Semi-Linear Construction and Clique Bound (Section 3.5)

This module formalizes the alternating semi-linear hypergraph construction and the upper bound on
its clique number from Section 3.5 of Jin and Tomon (`arXiv:2208.01010`) under standard Lean
axioms inside `namespace Papers.arxiv_2208_01010`:

1. **Alternating linear hypergraph (`altWeights`, `altLinForm`, `altSemiLinearHypergraph`)**:
   for `r = 2 * q + 2` (`q ≥ 1`) and weights `t : Fin (q + 1) → ℝ` (with `t_0 = 1` and
   `t_{i+1} = s_i * t_i`), the `(2 * q + 2)`-uniform hypergraph on `Fin N` whose edges are
   strictly increasing tuples `(x_0, ..., x_q, y_q, ..., y_0)` satisfying
   `∑ i, (-1)^i * t_i * (y_i - x_i) > 0`, together with proofs that it is order-fixed
   semi-linear of complexity `(1, 1)` (`altSemiLinearHypergraph_isSemiLinearOrder`) and
   primitive semi-linear (`altSemiLinearHypergraph_primitive`, witnessed by `altWitnessMatrix`).
2. **Shared logarithmic, step-selection, and pigeonhole helpers**: reusable utilities for both
   the clique bound in this file and the independence bound in `AlternatingLowerBound.lean`.
3. **Lemma 17 (`cliqueNum_altSemiLinearHypergraph_le`)**: upper bound on `ω(H)`.
-/

public section

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2208_01010

/-! ### 1. Alternating Weights, Linear Form, and Hypergraph Construction -/

section Construction

/-- Cumulative weight products `t_i = ∏_{j < i} s_j` (`t_0 = 1`, `t_{i+1} = s_i * t_i`). -/
def altWeights {q : ℕ} (s : Fin q → ℝ) (i : Fin (q + 1)) : ℝ :=
  ∏ j ∈ univ.filter (fun j : Fin q ↦ j.1 < i.1), s j

/-- Definitional unfolding of `altWeights`. -/
lemma altWeights_def {q : ℕ} (s : Fin q → ℝ) :
    altWeights s = fun i : Fin (q + 1) ↦
      ∏ j ∈ univ.filter (fun j : Fin q ↦ j.1 < i.1), s j := by
  rfl

/-- Base value `t_0 = 1` for `altWeights`. -/
@[simp, grind =] lemma altWeights_zero {q : ℕ} (s : Fin q → ℝ) :
    altWeights s 0 = 1 := by
  simp [altWeights]

/-- Recurrence `t_{k+1} = s_k * t_k` for `altWeights`. -/
lemma altWeights_succ {q : ℕ} (s : Fin q → ℝ) (k : ℕ) (hk : k < q) :
    altWeights s ⟨k + 1, by omega⟩ = s ⟨k, hk⟩ * altWeights s ⟨k, by omega⟩ := by
  unfold altWeights
  have hset : univ.filter (fun j : Fin q ↦ j.1 < k + 1) =
      insert ⟨k, hk⟩ (univ.filter (fun j : Fin q ↦ j.1 < k)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin q) ∉ univ.filter (fun j : Fin q ↦ j.1 < k) := by
    simp
  rw [hset, prod_insert hnotmem]

/-- Positivity of `altWeights s i` when all parameters `s j` are positive. -/
lemma altWeights_pos {q : ℕ} {s : Fin q → ℝ} (hs : ∀ j : Fin q, 0 < s j) (i : Fin (q + 1)) :
    0 < altWeights s i :=
  prod_pos fun j _ ↦ hs j

/-- The alternating linear form
`f_q(x_0, ..., x_q, y_q, ..., y_0) = ∑_{i=0}^q (-1)^i t_i (y_i - x_i)`. -/
def altLinForm {q : ℕ} (t : Fin (q + 1) → ℝ) (z : Fin (2 * q + 2) → ℝ) : ℝ :=
  ∑ i : Fin (q + 1), (-1 : ℝ) ^ i.1 * t i *
    (z ⟨2 * q + 1 - i.1, by omega⟩ - z ⟨i.1, by omega⟩)

/-- Definitional unfolding of `altLinForm`. -/
lemma altLinForm_def {q : ℕ} (t : Fin (q + 1) → ℝ) :
    altLinForm t = fun z : Fin (2 * q + 2) → ℝ ↦
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ i.1 * t i *
        (z ⟨2 * q + 1 - i.1, by omega⟩ - z ⟨i.1, by omega⟩) := by
  rfl

/-- Evaluation formula for `altLinForm`. -/
@[simp, grind =] lemma altLinForm_apply {q : ℕ} (t : Fin (q + 1) → ℝ)
    (z : Fin (2 * q + 2) → ℝ) :
    altLinForm t z = ∑ i : Fin (q + 1), (-1 : ℝ) ^ i.1 * t i *
      (z ⟨2 * q + 1 - i.1, by omega⟩ - z ⟨i.1, by omega⟩) := by
  rfl

/-- Translation invariance of `altLinForm`. -/
lemma altLinForm_add_const {q : ℕ} (t : Fin (q + 1) → ℝ) (z : Fin (2 * q + 2) → ℝ) (c : ℝ) :
    altLinForm t (fun k ↦ z k + c) = altLinForm t z := by
  simp only [altLinForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The `(2 * q + 2)`-uniform alternating semi-linear hypergraph on `Fin N`: an increasing
`(2 * q + 2)`-tuple `e` is an edge iff `altLinForm t (fun k ↦ ((e_k).1 + 1 : ℝ)) > 0`. -/
noncomputable def altSemiLinearHypergraph (q N : ℕ) (t : Fin (q + 1) → ℝ) :
    UniformHypergraph (2 * q + 2) (Fin N) := by
  classical
  exact ⟨(univ.powersetCard (2 * q + 2)).attach.filter
      (fun e ↦ 0 < altLinForm t
        (fun k ↦ ((e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 k).1 + 1 : ℝ)))
      |>.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨e, he_card⟩, _, rfl⟩
      exact (mem_powersetCard.mp he_card).2⟩

/-- Definitional unfolding of `altSemiLinearHypergraph`. -/
lemma altSemiLinearHypergraph_def (q N : ℕ) (t : Fin (q + 1) → ℝ) :
    (altSemiLinearHypergraph q N t).edges =
      (by
        classical
        exact ((univ.powersetCard (2 * q + 2)).attach.filter
          (fun e ↦ 0 < altLinForm t
            (fun k ↦ ((e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2 k).1 + 1 : ℝ)))
          |>.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rfl

/-- Edge membership characterization for `altSemiLinearHypergraph`. -/
@[simp, grind =] lemma mem_altSemiLinearHypergraph_edges_iff {q N : ℕ} {t : Fin (q + 1) → ℝ}
    {e : Finset (Fin N)} :
    e ∈ (altSemiLinearHypergraph q N t).edges ↔
      ∃ he : #e = 2 * q + 2,
        0 < altLinForm t (fun k ↦ ((e.orderEmbOfFin he k).1 + 1 : ℝ)) := by
  classical
  simp only [altSemiLinearHypergraph, mem_map, mem_filter, mem_attach,
    Function.Embedding.coeFn_mk, true_and, Subtype.exists]
  constructor
  · rintro ⟨e', he', hpos, rfl⟩
    exact ⟨(mem_powersetCard.mp he').2, hpos⟩
  · rintro ⟨he, hpos⟩
    exact ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩, hpos, rfl⟩

/-- Edge membership in `altSemiLinearHypergraph` when `#e = 2 * q + 2` is known. -/
lemma mem_altSemiLinearHypergraph_edges_of_card {q N : ℕ} {t : Fin (q + 1) → ℝ}
    {e : Finset (Fin N)} (he : #e = 2 * q + 2) :
    e ∈ (altSemiLinearHypergraph q N t).edges ↔
      0 < altLinForm t (fun k ↦ ((e.orderEmbOfFin he k).1 + 1 : ℝ)) := by
  rw [mem_altSemiLinearHypergraph_edges_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

/-- Edge membership in `altSemiLinearHypergraph` on the image of a strictly increasing tuple. -/
lemma image_mem_altSemiLinearHypergraph_edges_of_strictMono {q N : ℕ} {t : Fin (q + 1) → ℝ}
    {v : Fin (2 * q + 2) → Fin N} (hv : StrictMono v) :
    univ.image v ∈ (altSemiLinearHypergraph q N t).edges ↔
      0 < altLinForm t (fun k ↦ ((v k).1 : ℝ)) := by
  have hcard : #(univ.image v) = 2 * q + 2 := by
    rw [card_image_of_injective univ hv.injective, card_fin]
  rw [mem_altSemiLinearHypergraph_edges_of_card hcard]
  have hemb : (univ.image v).orderEmbOfFin hcard = v :=
    (orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem v (mem_univ i)) hv).symm
  rw [hemb, altLinForm_add_const]

/-- `altSemiLinearHypergraph q N t` is order-fixed semi-linear of complexity `(1, 1)`. -/
theorem altSemiLinearHypergraph_isSemiLinearOrder (q N : ℕ) (t : Fin (q + 1) → ℝ) :
    (altSemiLinearHypergraph q N t).IsSemiLinearOrder 1 1 := by
  rw [isSemiLinearOrder_iff]
  let P : Fin N → Fin 1 → ℝ := fun v _ ↦ (v.1 + 1 : ℝ)
  let f : Fin 1 → MvPolynomial (Fin (2 * q + 2) × Fin 1) ℝ :=
    fun _ ↦ ∑ i : Fin (q + 1), C ((-1 : ℝ) ^ i.1 * t i) *
      (X (⟨2 * q + 1 - i.1, by omega⟩, (0 : Fin 1)) - X (⟨i.1, by omega⟩, (0 : Fin 1)))
  let Φ : (Fin 1 → SignType) → Bool := fun u ↦ decide (u 0 = 1)
  refine ⟨P, f, Φ, fun _ ↦ ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub_le _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · ext e
    by_cases he : #e = 2 * q + 2
    · rw [mem_altSemiLinearHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
      dsimp only [Φ]
      rw [decide_eq_true_eq, semiAlgSignVec_apply, _root_.sign_eq_one_iff]
      have heval : semiAlgEval P (f 0) (e.orderEmbOfFin he) =
          altLinForm t (fun k ↦ ((e.orderEmbOfFin he k).1 + 1 : ℝ)) := by
        rw [semiAlgEval_def]
        dsimp only [f, P]
        rw [map_sum, altLinForm_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [map_mul, map_sub, eval_C, eval_X]
      rw [heval]
    · simp [he]

/-- `altSemiLinearHypergraph q N t` is semi-linear of complexity `(1, 1)`. -/
theorem altSemiLinearHypergraph_isSemiLinear (q N : ℕ) (t : Fin (q + 1) → ℝ) :
    (altSemiLinearHypergraph q N t).IsSemiLinear 1 1 :=
  (altSemiLinearHypergraph_isSemiLinearOrder q N t).isSemiAlg

/-- Explicit `(2 * q + 2) × N` primitive witness matrix for `altSemiLinearHypergraph q N t`,
satisfying `∑ k, altWitnessMatrix q N t k (v k) = - altLinForm t (fun k ↦ (v k).1 + 1)`. -/
def altWitnessMatrix (q N : ℕ) (t : Fin (q + 1) → ℝ) : Matrix (Fin (2 * q + 2)) (Fin N) ℝ :=
  fun k v ↦
    if h : k.1 < q + 1 then
      (-1 : ℝ) ^ k.1 * t ⟨k.1, h⟩ * ((v.1 + 1 : ℝ))
    else
      -((-1 : ℝ) ^ (2 * q + 1 - k.1) * t ⟨2 * q + 1 - k.1, by omega⟩ * ((v.1 + 1 : ℝ)))

/-- Definitional unfolding of `altWitnessMatrix`. -/
lemma altWitnessMatrix_def (q N : ℕ) (t : Fin (q + 1) → ℝ) :
    altWitnessMatrix q N t = fun k v ↦
      if h : k.1 < q + 1 then
        (-1 : ℝ) ^ k.1 * t ⟨k.1, h⟩ * ((v.1 + 1 : ℝ))
      else
        -((-1 : ℝ) ^ (2 * q + 1 - k.1) * t ⟨2 * q + 1 - k.1, by omega⟩ * ((v.1 + 1 : ℝ))) := by
  rfl

/-- Evaluating the column-sum of `altWitnessMatrix` yields `-altLinForm`. -/
lemma sum_altWitnessMatrix_eq_neg_altLinForm (q N : ℕ) (t : Fin (q + 1) → ℝ)
    (v : Fin (2 * q + 2) → Fin N) :
    ∑ k : Fin (2 * q + 2), altWitnessMatrix q N t k (v k) =
      -altLinForm t (fun k ↦ ((v k).1 + 1 : ℝ)) := by
  have hsplit : (univ : Finset (Fin (2 * q + 2))) =
      univ.filter (fun k : Fin (2 * q + 2) ↦ k.1 < q + 1) ∪
      univ.filter (fun k : Fin (2 * q + 2) ↦ ¬k.1 < q + 1) := by
    ext k
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (univ.filter (fun k : Fin (2 * q + 2) ↦ k.1 < q + 1))
      (univ.filter (fun k : Fin (2 * q + 2) ↦ ¬k.1 < q + 1)) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  rw [hsplit, sum_union hdisj]
  have hleft : ∑ k ∈ univ.filter (fun k : Fin (2 * q + 2) ↦ k.1 < q + 1),
      altWitnessMatrix q N t k (v k) =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ i.1 * t i * ((v ⟨i.1, by omega⟩).1 + 1 : ℝ) := by
    refine sum_nbij' (fun k ↦ ⟨min k.1 q, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩)
      (fun k _ ↦ mem_univ _) (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.2⟩) ?_ ?_ ?_
    · intro k hk
      have hk' : k.1 < q + 1 := (mem_filter.mp hk).2
      ext; dsimp; omega
    · intro i _
      ext; dsimp; omega
    · intro k hk
      have hk' : k.1 < q + 1 := (mem_filter.mp hk).2
      simp only [altWitnessMatrix, hk', ↓reduceDIte]
      have hmin : min k.1 q = k.1 := by omega
      congr 1
      · congr 1
        · exact congrArg (fun n ↦ (-1 : ℝ) ^ n) hmin.symm
        · exact congrArg t (Fin.ext hmin.symm)
      · exact congrArg (fun x : Fin N ↦ (x.1 + 1 : ℝ)) (congrArg v (Fin.ext hmin.symm))
  have hright : ∑ k ∈ univ.filter (fun k : Fin (2 * q + 2) ↦ ¬k.1 < q + 1),
      altWitnessMatrix q N t k (v k) =
      ∑ i : Fin (q + 1),
        -((-1 : ℝ) ^ i.1 * t i * ((v ⟨2 * q + 1 - i.1, by omega⟩).1 + 1 : ℝ)) := by
    refine sum_nbij' (fun k ↦ ⟨min (2 * q + 1 - k.1) q, by omega⟩)
      (fun i ↦ ⟨2 * q + 1 - i.1, by omega⟩)
      (fun k _ ↦ mem_univ _) (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩) ?_ ?_ ?_
    · intro k hk
      have hk' : ¬k.1 < q + 1 := (mem_filter.mp hk).2
      ext; dsimp; omega
    · intro i _
      ext; dsimp; omega
    · intro k hk
      have hk' : ¬k.1 < q + 1 := (mem_filter.mp hk).2
      simp only [altWitnessMatrix, hk', ↓reduceDIte]
      have hmin : min (2 * q + 1 - k.1) q = 2 * q + 1 - k.1 := by omega
      have hsub : 2 * q + 1 - min (2 * q + 1 - k.1) q = k.1 := by omega
      congr 1
      congr 1
      · congr 1
        · exact congrArg (fun n ↦ (-1 : ℝ) ^ n) hmin.symm
        · exact congrArg t (Fin.ext hmin.symm)
      · exact congrArg (fun x : Fin N ↦ (x.1 + 1 : ℝ)) (congrArg v (Fin.ext hsub.symm))
  rw [hleft, hright, ← sum_add_distrib, altLinForm_apply, ← sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `altSemiLinearHypergraph q N t` is primitive semi-linear, witnessed by `altWitnessMatrix`. -/
theorem altSemiLinearHypergraph_primitive (q N : ℕ) (t : Fin (q + 1) → ℝ) :
    ∃ P : Matrix (Fin (2 * q + 2)) (Fin N) ℝ,
      ∀ e : Finset (Fin N), e ∈ (altSemiLinearHypergraph q N t).edges ↔
        ∃ he : #e = 2 * q + 2,
          ∑ k : Fin (2 * q + 2), P k (e.orderEmbOfFin he k) < 0 := by
  refine ⟨altWitnessMatrix q N t, fun e ↦ ?_⟩
  rw [mem_altSemiLinearHypergraph_edges_iff]
  refine exists_congr fun he ↦ ?_
  rw [sum_altWitnessMatrix_eq_neg_altLinForm]
  constructor <;> intro h <;> linarith

/-- Fixed primitive description `(f_prim, Φ_prim)` of complexity `(r, 1, 1)` for `r`-uniform
primitive semi-linear hypergraphs. -/
noncomputable def primitiveDescPoly (r : ℕ) : Fin 1 → MvPolynomial (Fin r × Fin r) ℝ :=
  fun _ ↦ ∑ k : Fin r, X (k, k)

/-- Definitional unfolding of `primitiveDescPoly`. -/
lemma primitiveDescPoly_def (r : ℕ) :
    primitiveDescPoly r = fun _ ↦ ∑ k : Fin r, X (k, k) := by
  rfl

/-- Total degree bound for `primitiveDescPoly`. -/
lemma totalDegree_primitiveDescPoly_le (r : ℕ) (j : Fin 1) :
    (primitiveDescPoly r j).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun k _ ↦ (totalDegree_X (k, k)).le

/-- `altSemiLinearHypergraph q N t` has the fixed primitive `(2 * q + 2, 1, 1)` description. -/
theorem altSemiLinearHypergraph_hasSemiAlgDescOrder_primitive (q N : ℕ) (t : Fin (q + 1) → ℝ) :
    (altSemiLinearHypergraph q N t).HasSemiAlgDescOrder
      (primitiveDescPoly (2 * q + 2)) (fun u ↦ decide (u 0 = -1)) := by
  rw [hasSemiAlgDescOrder_iff]
  refine ⟨fun v k ↦ altWitnessMatrix q N t k v, ?_⟩
  ext e
  by_cases he : #e = 2 * q + 2
  · rw [mem_altSemiLinearHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
    rw [decide_eq_true_eq, semiAlgSignVec_apply, _root_.sign_eq_neg_one_iff]
    have heval : semiAlgEval (fun v k ↦ altWitnessMatrix q N t k v)
        (primitiveDescPoly (2 * q + 2) 0) (e.orderEmbOfFin he) =
        ∑ k : Fin (2 * q + 2), altWitnessMatrix q N t k (e.orderEmbOfFin he k) := by
      rw [semiAlgEval_def, primitiveDescPoly, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eval_X]
    rw [heval, sum_altWitnessMatrix_eq_neg_altLinForm]
    constructor <;> intro h <;> linarith
  · simp [he]

end Construction

/-! ### 2. Shared Logarithmic, Step-Selection, and Pigeonhole Helpers -/

section Helpers

/-- Pair adjacent terms in a sum over `Fin (2 * m)`. -/
lemma sum_fin_two_mul {m : ℕ} (g : ℕ → ℝ) :
    ∑ i : Fin (2 * m), g i.1 = ∑ j : Fin m, (g (2 * j.1) + g (2 * j.1 + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    have h1 : ∑ i : Fin (2 * (m + 1)), g i.1 =
        (∑ i : Fin (2 * m), g i.1) + (g (2 * m) + g (2 * m + 1)) := by
      rw [Fin.sum_univ_eq_sum_range g (2 * (m + 1)), Fin.sum_univ_eq_sum_range g (2 * m),
        show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ]
      ring
    exact h1

private lemma log_two_lt_quarter_log {v : ℝ} (hv : (10 ^ 6 : ℝ) ≤ v) :
    Real.log 2 < (1 / 4 : ℝ) * Real.log v := by
  have h16 : (16 : ℝ) < v := by linarith
  have hlog : Real.log 16 < Real.log v := Real.log_lt_log (by norm_num) h16
  have h16eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16eq, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_div_two_gt_three_fourths_log {v : ℝ} (hv : (10 ^ 6 : ℝ) ≤ v) :
    (3 / 4 : ℝ) * Real.log v < Real.log (v / 2) := by
  have hvpos : (0 : ℝ) < v := by linarith
  rw [Real.log_div hvpos.ne' (by norm_num)]
  linarith [log_two_lt_quarter_log hv]

private lemma log_two_mul_lt_five_fourths_log {u : ℝ} (hu : (10 ^ 6 : ℝ) ≤ u) :
    Real.log (2 * u) < (5 / 4 : ℝ) * Real.log u := by
  have hupos : (0 : ℝ) < u := by linarith
  rw [Real.log_mul (by norm_num) hupos.ne']
  linarith [log_two_lt_quarter_log hu]

private lemma log_pos_of_million_le {v : ℝ} (hv : (10 ^ 6 : ℝ) ≤ v) : 0 < Real.log v :=
  Real.log_pos (by linarith)

/-- Lower bound `1 < Real.log v` for `v ≥ 10 ^ 6`. -/
lemma one_lt_log_of_million_le {v : ℝ} (hv : (10 ^ 6 : ℝ) ≤ v) : 1 < Real.log v := by
  have h3 : Real.exp 1 < v := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  have := Real.log_lt_log (Real.exp_pos 1) h3
  rwa [Real.log_exp] at this

private lemma exists_first_step {n N : ℕ} {b : ℕ → ℝ} {s0 : ℝ}
    (hb_ge_one : ∀ i < n / 2, (1 : ℝ) ≤ b i)
    (hb_lt_N : b 0 < (N : ℝ))
    (hs0 : (10 ^ 6 : ℝ) ≤ s0) (hN : s0 < (N : ℝ))
    (hbound : 5 * (Real.log (N : ℝ) / Real.log s0) < (n / 2 : ℕ)) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ (k0 : ℝ) ≤ 5 * (Real.log (N : ℝ) / Real.log s0) ∧
      b (k0 - 1) < s0 / 2 * b k0 := by
  have hlog_s0 : 0 < Real.log s0 := log_pos_of_million_le hs0
  have hlog_N_gt : Real.log s0 < Real.log (N : ℝ) := Real.log_lt_log (by linarith) hN
  have hR : 1 < Real.log (N : ℝ) / Real.log s0 := (one_lt_div hlog_s0).mpr hlog_N_gt
  set L : ℕ := Nat.floor (5 * (Real.log (N : ℝ) / Real.log s0))
  have hL_le : (L : ℝ) ≤ 5 * (Real.log (N : ℝ) / Real.log s0) :=
    Nat.floor_le (by linarith)
  have hL_gt : 5 * (Real.log (N : ℝ) / Real.log s0) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
  have hL_ge : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hL_lt_half : L < n / 2 := by
    have : (L : ℝ) < (n / 2 : ℕ) := hL_le.trans_lt hbound
    exact_mod_cast this
  by_contra hnone
  push Not at hnone
  have hfail : ∀ i, 1 ≤ i → i ≤ L → s0 / 2 * b i ≤ b (i - 1) := fun i hi1 hiL ↦
    hnone i hi1 ((Nat.cast_le.mpr hiL).trans hL_le)
  have hchain : ∀ d ≤ L, (s0 / 2) ^ d * b d ≤ b 0 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hfail (d + 1) (by omega) hd
      have h2 := ih (by omega)
      have hnonneg : 0 ≤ (s0 / 2) ^ d := by positivity
      calc (s0 / 2) ^ (d + 1) * b (d + 1)
          = (s0 / 2) ^ d * (s0 / 2 * b (d + 1)) := by ring
        _ ≤ (s0 / 2) ^ d * b d := mul_le_mul_of_nonneg_left h1 hnonneg
        _ ≤ b 0 := h2
  have hpow_lt : (s0 / 2) ^ L < (N : ℝ) := by
    have h1 := hchain L le_rfl
    have h2 := hb_ge_one L hL_lt_half
    have hpow_pos : 0 < (s0 / 2) ^ L := by positivity
    nlinarith
  have hlog_pow : (L : ℝ) * Real.log (s0 / 2) < Real.log (N : ℝ) := by
    have h := Real.log_lt_log (by positivity) hpow_lt
    rwa [Real.log_pow] at h
  have hlog_half : (3 / 4 : ℝ) * Real.log s0 < Real.log (s0 / 2) :=
    log_div_two_gt_three_fourths_log hs0
  have hL4 : 4 * (Real.log (N : ℝ) / Real.log s0) < (L : ℝ) := by linarith
  have hprod : 3 * Real.log (N : ℝ) < (L : ℝ) * Real.log (s0 / 2) := by
    have hpos1 : 0 < 4 * (Real.log (N : ℝ) / Real.log s0) := by linarith
    have hpos2 : 0 < (3 / 4 : ℝ) * Real.log s0 := by positivity
    have hmul := mul_lt_mul'' hL4 hlog_half hpos1.le hpos2.le
    have hsimp : 4 * (Real.log (N : ℝ) / Real.log s0) * ((3 / 4 : ℝ) * Real.log s0) =
        3 * Real.log (N : ℝ) := by field_simp
    linarith
  linarith

/-- Step-selection lemma: within `5 * log u / log v` steps after `prev`, a positive strictly
decreasing sequence `b` exhibits either a mild drop `b (nxt - 1) < (v / 2) * b nxt` or a sharp
overall decay `2 * u * b (nxt - 1) < b prev`. -/
lemma exists_next_step {n : ℕ} {b : ℕ → ℝ} {prev : ℕ} {u v : ℝ}
    (hb_pos : ∀ i < n / 2, 0 < b i)
    (hb_anti : ∀ i j, i < j → j < n / 2 → b j < b i)
    (hvu : v < u) (hv : (10 ^ 6 : ℝ) ≤ v)
    (hbound : (prev : ℝ) + 5 * (Real.log u / Real.log v) < (n / 2 : ℕ)) :
    ∃ nxt : ℕ, prev + 2 ≤ nxt ∧
      (nxt : ℝ) ≤ (prev : ℝ) + 5 * (Real.log u / Real.log v) ∧
      (b (nxt - 1) < v / 2 * b nxt ∨ 2 * u * b (nxt - 1) < b prev) := by
  have hu : (10 ^ 6 : ℝ) ≤ u := hv.trans hvu.le
  have hlog_v : 0 < Real.log v := log_pos_of_million_le hv
  have hlog_u : Real.log v < Real.log u := Real.log_lt_log (by linarith) hvu
  have hR : 1 < Real.log u / Real.log v := (one_lt_div hlog_v).mpr hlog_u
  set L : ℕ := Nat.floor (5 * (Real.log u / Real.log v))
  have hL_le : (L : ℝ) ≤ 5 * (Real.log u / Real.log v) := Nat.floor_le (by linarith)
  have hL_gt : 5 * (Real.log u / Real.log v) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
  have hL_ge4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hprevL_lt : prev + L < n / 2 := by
    have : ((prev + L : ℕ) : ℝ) < (n / 2 : ℕ) := by
      push_cast; linarith
    exact_mod_cast this
  by_contra hnone
  push Not at hnone
  have hfail : ∀ i, prev + 2 ≤ i → i ≤ prev + L →
      v / 2 * b i ≤ b (i - 1) ∧ b prev ≤ 2 * u * b (i - 1) := by
    intro i hi1 hi2
    have hiR : (i : ℝ) ≤ (prev : ℝ) + (L : ℝ) := by exact_mod_cast hi2
    exact hnone i hi1 (by linarith)
  have hchain : ∀ d ≤ L - 2, (v / 2) ^ d * b (prev + 1 + d) ≤ b (prev + 1) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := (hfail (prev + 2 + d) (by omega) (by omega)).1
      have hsub : prev + 2 + d - 1 = prev + 1 + d := by omega
      have hadd : prev + 1 + (d + 1) = prev + 2 + d := by omega
      rw [hsub] at h1
      rw [hadd]
      have h2 := ih (by omega)
      have hnonneg : 0 ≤ (v / 2) ^ d := by positivity
      calc (v / 2) ^ (d + 1) * b (prev + 2 + d)
          = (v / 2) ^ d * (v / 2 * b (prev + 2 + d)) := by ring
        _ ≤ (v / 2) ^ d * b (prev + 1 + d) := mul_le_mul_of_nonneg_left h1 hnonneg
        _ ≤ b (prev + 1) := h2
  have hstep1 := hchain (L - 2) le_rfl
  have hidx1 : prev + 1 + (L - 2) = prev + L - 1 := by omega
  rw [hidx1] at hstep1
  have hlt_prev : b (prev + 1) < b prev := hb_anti prev (prev + 1) (by omega) (by omega)
  have hstep2 : b prev ≤ 2 * u * b (prev + L - 1) :=
    (hfail (prev + L) (by omega) le_rfl).2
  have hb_last_pos : 0 < b (prev + L - 1) := hb_pos (prev + L - 1) (by omega)
  have hpow_lt : (v / 2) ^ (L - 2) < 2 * u := by
    have hmul : (v / 2) ^ (L - 2) * b (prev + L - 1) < 2 * u * b (prev + L - 1) := by
      linarith
    exact lt_of_mul_lt_mul_right hmul hb_last_pos.le
  have hlog_pow : ((L - 2 : ℕ) : ℝ) * Real.log (v / 2) < Real.log (2 * u) := by
    have h := Real.log_lt_log (by positivity) hpow_lt
    rwa [Real.log_pow] at h
  have hlog_half : (3 / 4 : ℝ) * Real.log v < Real.log (v / 2) :=
    log_div_two_gt_three_fourths_log hv
  have hlog_2u : Real.log (2 * u) < (5 / 4 : ℝ) * Real.log u :=
    log_two_mul_lt_five_fourths_log hu
  have hLm2 : 2 * (Real.log u / Real.log v) < ((L - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    linarith
  have hprod : (3 / 2 : ℝ) * Real.log u < ((L - 2 : ℕ) : ℝ) * Real.log (v / 2) := by
    have hpos1 : 0 < 2 * (Real.log u / Real.log v) := by linarith
    have hpos2 : 0 < (3 / 4 : ℝ) * Real.log v := by positivity
    have hmul := mul_lt_mul'' hLm2 hlog_half hpos1.le hpos2.le
    have hsimp : 2 * (Real.log u / Real.log v) * ((3 / 4 : ℝ) * Real.log v) =
        (3 / 2 : ℝ) * Real.log u := by
      calc 2 * (Real.log u / Real.log v) * ((3 / 4 : ℝ) * Real.log v)
          = (3 / 2 : ℝ) * Real.log u * (Real.log v / Real.log v) := by ring
        _ = (3 / 2 : ℝ) * Real.log u := by rw [div_self hlog_v.ne', mul_one]
    linarith
  linarith

/-- Pigeonhole gap lemma: among the middle points strictly between indices `kp` and `n - 1 - kp`,
there is an adjacent pair whose gap is smaller than `(a_{n - 1 - kp} - a_{kp}) / (2 * sq)`. -/
lemma exists_small_gap {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    {kp : ℕ} {sq : ℝ} (hsq : 0 < sq)
    (hkn : 2 * kp + 3 ≤ n)
    (hgap : (2 * kp : ℝ) + 2 * sq + 3 ≤ (n : ℝ)) :
    ∃ (idx : ℕ) (_ : kp + 1 ≤ idx) (_ : idx + 1 ≤ n - 2 - kp),
      2 * sq * (a ⟨idx + 1, by omega⟩ - a ⟨idx, by omega⟩) <
        a ⟨n - 1 - kp, by omega⟩ - a ⟨kp, by omega⟩ := by
  set M : ℕ := n - 2 - kp - (kp + 1)
  have hM_ge_real : 2 * sq ≤ (M : ℝ) := by
    have hsub : (M : ℝ) = (n : ℝ) - 2 * kp - 3 := by
      dsimp only [M]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    linarith
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by linarith) hM_ge_real
    exact_mod_cast this
  have hsum : ∑ j : Fin M,
      (a ⟨kp + 1 + j.1 + 1, by omega⟩ - a ⟨kp + 1 + j.1, by omega⟩) =
      a ⟨kp + 1 + M, by omega⟩ - a ⟨kp + 1, by omega⟩ := by
    have htele : ∀ d : ℕ, (hd : d ≤ M) →
        ∑ j : Fin d, (a ⟨kp + 1 + j.1 + 1, by omega⟩ - a ⟨kp + 1 + j.1, by omega⟩) =
          a ⟨kp + 1 + d, by omega⟩ - a ⟨kp + 1, by omega⟩ := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring_nf
    exact htele M le_rfl
  have hend_lt : a ⟨kp + 1 + M, by omega⟩ - a ⟨kp + 1, by omega⟩ <
      a ⟨n - 1 - kp, by omega⟩ - a ⟨kp, by omega⟩ := by
    have h1 : a ⟨kp + 1 + M, by omega⟩ < a ⟨n - 1 - kp, by omega⟩ :=
      ha (Fin.mk_lt_mk.mpr (by omega))
    have h2 : a ⟨kp, by omega⟩ < a ⟨kp + 1, by omega⟩ :=
      ha (Fin.mk_lt_mk.mpr (by omega))
    linarith
  have hex : ∃ j : Fin M,
      (M : ℝ) * (a ⟨kp + 1 + j.1 + 1, by omega⟩ - a ⟨kp + 1 + j.1, by omega⟩) ≤
        a ⟨kp + 1 + M, by omega⟩ - a ⟨kp + 1, by omega⟩ := by
    by_contra h
    push Not at h
    have hne : (univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, hM_pos⟩, mem_univ _⟩
    have hsum_gt : ∑ _j : Fin M, (a ⟨kp + 1 + M, by omega⟩ - a ⟨kp + 1, by omega⟩) <
        ∑ j : Fin M,
          ((M : ℝ) * (a ⟨kp + 1 + j.1 + 1, by omega⟩ - a ⟨kp + 1 + j.1, by omega⟩)) :=
      sum_lt_sum_of_nonempty hne fun j _ ↦ h j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, hsum] at hsum_gt
    linarith
  rcases hex with ⟨j, hle⟩
  refine ⟨kp + 1 + j.1, by omega, by omega, ?_⟩
  have hdiff_pos : 0 < a ⟨kp + 1 + j.1 + 1, by omega⟩ - a ⟨kp + 1 + j.1, by omega⟩ := by
    have := ha (show (⟨kp + 1 + j.1, by omega⟩ : Fin n) < ⟨kp + 1 + j.1 + 1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    linarith
  have hmul : 2 * sq * (a ⟨kp + 1 + j.1 + 1, by omega⟩ - a ⟨kp + 1 + j.1, by omega⟩) ≤
      (M : ℝ) * (a ⟨kp + 1 + j.1 + 1, by omega⟩ - a ⟨kp + 1 + j.1, by omega⟩) :=
    mul_le_mul_of_nonneg_right hM_ge_real hdiff_pos.le
  linarith

/-- Lower bound `10 ^ 6 ≤ s i` for every index of a strictly decreasing parameter sequence
whose last entry is at least `10 ^ 6`. -/
lemma param_ge_million {q : ℕ} {s : Fin q → ℝ} (hq : 1 ≤ q) (hs : StrictAnti s)
    (hsq : (10 ^ 6 : ℝ) ≤ s ⟨q - 1, by omega⟩) (i : Fin q) :
    (10 ^ 6 : ℝ) ≤ s i := by
  have hle : i ≤ ⟨q - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  exact hsq.trans (hs.antitone hle)

end Helpers

/-! ### 3. Lemma 17: Upper Bound on Clique Number -/

section Lemma17

private lemma exists_clique_seq {q n N : ℕ} {s : Fin q → ℝ} {b : ℕ → ℝ}
    (hq : 1 ≤ q) (hs : StrictAnti s) (hsq : (10 ^ 6 : ℝ) ≤ s ⟨q - 1, by omega⟩)
    (hN : s ⟨0, by omega⟩ < (N : ℝ))
    (hb_ge_one : ∀ i < n / 2, (1 : ℝ) ≤ b i)
    (hb_anti : ∀ i j, i < j → j < n / 2 → b j < b i)
    (hb_lt_N : b 0 < (N : ℝ))
    (hbound : 5 * (Real.log (N : ℝ) / Real.log (s ⟨0, by omega⟩)) +
      5 * ∑ i : Fin ((q - 1) / 2),
        Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) <
        (n / 2 : ℕ)) :
    ∀ p : ℕ, (hp : p ≤ (q - 1) / 2) →
      ∃ k : Fin (p + 1) → ℕ,
        1 ≤ k ⟨0, by omega⟩ ∧
        b (k ⟨0, by omega⟩ - 1) < s ⟨0, by omega⟩ / 2 * b (k ⟨0, by omega⟩) ∧
        (∀ j : ℕ, (hj : j < p) →
          k ⟨j, by omega⟩ + 2 ≤ k ⟨j + 1, by omega⟩ ∧
          (b (k ⟨j + 1, by omega⟩ - 1) < s ⟨2 * j + 2, by omega⟩ / 2 * b (k ⟨j + 1, by omega⟩) ∨
           2 * s ⟨2 * j + 1, by omega⟩ * b (k ⟨j + 1, by omega⟩ - 1) < b (k ⟨j, by omega⟩))) ∧
        (k ⟨p, by omega⟩ : ℝ) ≤ 5 * (Real.log (N : ℝ) / Real.log (s ⟨0, by omega⟩)) +
          5 * ∑ i : Fin p,
            Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) := by
  let g : ℕ → ℝ := fun i ↦
    if hi : i < (q - 1) / 2 then
      Real.log (s ⟨2 * i + 1, by omega⟩) / Real.log (s ⟨2 * i + 2, by omega⟩)
    else 0
  have hg_nn : ∀ i : ℕ, 0 ≤ g i := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · exact div_nonneg
        (log_pos_of_million_le (param_ge_million hq hs hsq ⟨2 * i + 1, by omega⟩)).le
        (log_pos_of_million_le (param_ge_million hq hs hsq ⟨2 * i + 2, by omega⟩)).le
    · exact le_rfl
  have hg_sum : ∀ m : ℕ, (hm : m ≤ (q - 1) / 2) →
      ∑ i : Fin m, Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) =
        ∑ i ∈ range m, g i := by
    intro m hm
    rw [← Fin.sum_univ_eq_sum_range g m]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < (q - 1) / 2 := lt_of_lt_of_le i.2 hm
    simp only [g, hi, ↓reduceDIte]
  intro p hp
  induction p with
  | zero =>
    have hsum_nn : 0 ≤ ∑ i : Fin ((q - 1) / 2),
        Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) := by
      rw [hg_sum _ le_rfl]
      exact sum_nonneg fun i _ ↦ hg_nn i
    have hb0 : 5 * (Real.log (N : ℝ) / Real.log (s ⟨0, by omega⟩)) < (n / 2 : ℕ) := by linarith
    rcases exists_first_step hb_ge_one hb_lt_N
        (param_ge_million hq hs hsq ⟨0, by omega⟩) hN hb0 with ⟨k0, hk0_ge, hk0_le, hk0_cond⟩
    refine ⟨fun _ ↦ k0, hk0_ge, hk0_cond, fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩
    simpa using hk0_le
  | succ p ih =>
    rcases ih (by omega) with ⟨k, hk0, hcond0, hstep, hkp⟩
    have hpart_le : ∑ i : Fin (p + 1),
        Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) ≤
        ∑ i : Fin ((q - 1) / 2),
          Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) := by
      rw [hg_sum (p + 1) hp, hg_sum _ le_rfl]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hp) fun i _ _ ↦ hg_nn i
    have hsum_succ : ∑ i : Fin (p + 1),
        Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩) =
        (∑ i : Fin p,
          Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩)) +
        Real.log (s ⟨2 * p + 1, by omega⟩) / Real.log (s ⟨2 * p + 2, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hnext_bound : (k ⟨p, by omega⟩ : ℝ) +
        5 * (Real.log (s ⟨2 * p + 1, by omega⟩) / Real.log (s ⟨2 * p + 2, by omega⟩)) <
        (n / 2 : ℕ) := by
      linarith
    have hvu : s ⟨2 * p + 2, by omega⟩ < s ⟨2 * p + 1, by omega⟩ :=
      hs (Fin.mk_lt_mk.mpr (by omega))
    have hb_pos : ∀ i < n / 2, 0 < b i := fun i hi ↦ lt_of_lt_of_le zero_lt_one (hb_ge_one i hi)
    rcases exists_next_step hb_pos hb_anti hvu
        (param_ge_million hq hs hsq ⟨2 * p + 2, by omega⟩) hnext_bound with
      ⟨nxt, hnxt_ge, hnxt_le, hnxt_cond⟩
    let k' : Fin (p + 2) → ℕ := fun i ↦ if hi : i.1 ≤ p then k ⟨i.1, by omega⟩ else nxt
    refine ⟨k', ?_, ?_, ?_, ?_⟩
    · simp only [k', Nat.zero_le, ↓reduceDIte]; exact hk0
    · simp only [k', Nat.zero_le, ↓reduceDIte]; exact hcond0
    · intro j hj
      by_cases hjp : j < p
      · have h1 : k' ⟨j, by omega⟩ = k ⟨j, by omega⟩ := by
          simp only [k', show j ≤ p by omega, ↓reduceDIte]
        have h2 : k' ⟨j + 1, by omega⟩ = k ⟨j + 1, by omega⟩ := by
          simp only [k', show j + 1 ≤ p by omega, ↓reduceDIte]
        rw [h1, h2]
        exact hstep j hjp
      · have hjeq : j = p := by omega
        subst hjeq
        have h1 : k' ⟨j, by omega⟩ = k ⟨j, by omega⟩ := by
          simp only [k', le_rfl, ↓reduceDIte]
        have h2 : k' ⟨j + 1, by omega⟩ = nxt := by
          simp only [k', show ¬j + 1 ≤ j by omega, ↓reduceDIte]
        rw [h1, h2]
        exact ⟨hnxt_ge, hnxt_cond⟩
    · have hlast : k' ⟨p + 1, by omega⟩ = nxt := by
        simp only [k', show ¬p + 1 ≤ p by omega, ↓reduceDIte]
      rw [hlast, hsum_succ]
      linarith

private lemma clique_telescope {q p : ℕ} {s : Fin q → ℝ} {b : ℕ → ℝ} {k : Fin (p + 1) → ℕ}
    (hp : 2 * p + 1 ≤ q) (hs_pos : ∀ j : Fin q, 0 < s j)
    (hb_pos : ∀ j : Fin (p + 1), 0 < b (k j))
    (h0 : b (k ⟨0, by omega⟩ - 1) < s ⟨0, by omega⟩ / 2 * b (k ⟨0, by omega⟩))
    (hstep : ∀ j : ℕ, (hj : j < p) →
      b (k ⟨j + 1, by omega⟩ - 1) < s ⟨2 * j + 2, by omega⟩ / 2 * b (k ⟨j + 1, by omega⟩) ∨
      2 * s ⟨2 * j + 1, by omega⟩ * b (k ⟨j + 1, by omega⟩ - 1) < b (k ⟨j, by omega⟩)) :
    ∀ l : ℕ, (hl : l ≤ p) →
      ∑ i : Fin (l + 1),
        (altWeights s ⟨2 * i.1, by omega⟩ * b (k ⟨i.1, by omega⟩ - 1) -
         altWeights s ⟨2 * i.1 + 1, by omega⟩ * b (k ⟨i.1, by omega⟩)) <
        -(altWeights s ⟨2 * l + 1, by omega⟩ / 2) * b (k ⟨l, by omega⟩) := by
  intro l hl
  induction l with
  | zero =>
    rw [Fin.sum_univ_one]
    have ht0 : altWeights s ⟨0, by omega⟩ = 1 := altWeights_zero s
    have ht1 : altWeights s ⟨1, by omega⟩ = s ⟨0, by omega⟩ := by
      rw [show (⟨1, by omega⟩ : Fin (q + 1)) = ⟨0 + 1, by omega⟩ from rfl,
        altWeights_succ s 0 (by omega), ht0, mul_one]
    change altWeights s ⟨0, by omega⟩ * b (k ⟨0, by omega⟩ - 1) -
      altWeights s ⟨1, by omega⟩ * b (k ⟨0, by omega⟩) < _
    rw [ht0, ht1]
    linarith
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (by omega)
    have ht_prev_pos : 0 < altWeights s ⟨2 * l + 1, by omega⟩ :=
      altWeights_pos hs_pos ⟨2 * l + 1, by omega⟩
    have ht_even_pos : 0 < altWeights s ⟨2 * l + 2, by omega⟩ :=
      altWeights_pos hs_pos ⟨2 * l + 2, by omega⟩
    have ht_odd_pos : 0 < altWeights s ⟨2 * l + 3, by omega⟩ :=
      altWeights_pos hs_pos ⟨2 * l + 3, by omega⟩
    have hb_prev_pos : 0 < b (k ⟨l, by omega⟩) := hb_pos ⟨l, by omega⟩
    have hb_cur_pos : 0 < b (k ⟨l + 1, by omega⟩) := hb_pos ⟨l + 1, by omega⟩
    have ht_even_eq : altWeights s ⟨2 * l + 2, by omega⟩ =
        s ⟨2 * l + 1, by omega⟩ * altWeights s ⟨2 * l + 1, by omega⟩ :=
      altWeights_succ s (2 * l + 1) (by omega)
    have ht_odd_eq : altWeights s ⟨2 * l + 3, by omega⟩ =
        s ⟨2 * l + 2, by omega⟩ * altWeights s ⟨2 * l + 2, by omega⟩ :=
      altWeights_succ s (2 * l + 2) (by omega)
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases hstep l (by omega) with hcase1 | hcase2
    · have hih0 : ∑ i : Fin (l + 1),
          (altWeights s ⟨2 * i.1, by omega⟩ * b (k ⟨i.1, by omega⟩ - 1) -
           altWeights s ⟨2 * i.1 + 1, by omega⟩ * b (k ⟨i.1, by omega⟩)) < 0 := by
        nlinarith
      have hterm : altWeights s ⟨2 * (l + 1), by omega⟩ * b (k ⟨l + 1, by omega⟩ - 1) <
          altWeights s ⟨2 * (l + 1) + 1, by omega⟩ / 2 * b (k ⟨l + 1, by omega⟩) := by
        have hmul := mul_lt_mul_of_pos_left hcase1 ht_even_pos
        have h1 : altWeights s ⟨2 * (l + 1), by omega⟩ =
            altWeights s ⟨2 * l + 2, by omega⟩ := rfl
        have h2 : altWeights s ⟨2 * (l + 1) + 1, by omega⟩ =
            altWeights s ⟨2 * l + 3, by omega⟩ := rfl
        rw [h1, h2, ht_odd_eq]
        linarith
      linarith
    · have hterm : altWeights s ⟨2 * (l + 1), by omega⟩ * b (k ⟨l + 1, by omega⟩ - 1) <
          altWeights s ⟨2 * l + 1, by omega⟩ / 2 * b (k ⟨l, by omega⟩) := by
        have hmul := mul_lt_mul_of_pos_left hcase2 ht_prev_pos
        have h1 : altWeights s ⟨2 * (l + 1), by omega⟩ =
            altWeights s ⟨2 * l + 2, by omega⟩ := rfl
        rw [h1, ht_even_eq]
        linarith
      have hpos_last : 0 < altWeights s ⟨2 * (l + 1) + 1, by omega⟩ * b (k ⟨l + 1, by omega⟩) :=
        mul_pos ht_odd_pos hb_cur_pos
      linarith

/-- **Lemma 17** (`lemma:clique`): upper bound on the clique number of
`altSemiLinearHypergraph q N (altWeights s)`. -/
theorem cliqueNum_altSemiLinearHypergraph_le {q N : ℕ} {s : Fin q → ℝ}
    (hq : 1 ≤ q) (hs : StrictAnti s) (hsq : (10 ^ 6 : ℝ) ≤ s ⟨q - 1, by omega⟩)
    (hN : s ⟨0, by omega⟩ < (N : ℝ)) :
    ((altSemiLinearHypergraph q N (altWeights s)).cliqueNum : ℝ) ≤
      10 * (s ⟨q - 1, by omega⟩ + 2 + Real.log (N : ℝ) / Real.log (s ⟨0, by omega⟩) +
        ∑ i : Fin ((q - 1) / 2),
          Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩)) := by
  classical
  have hr : 1 ≤ 2 * q + 2 := by omega
  obtain ⟨C, hC⟩ := (altSemiLinearHypergraph q N (altWeights s)).exists_isNClique_cliqueNum hr
  set n : ℕ := #C
  have hcard : (altSemiLinearHypergraph q N (altWeights s)).cliqueNum = n := hC.card_eq.symm
  rw [hcard]
  by_contra hgt
  push Not at hgt
  set p : ℕ := (q - 1) / 2
  set S_sum : ℝ := ∑ i : Fin ((q - 1) / 2),
    Real.log (s ⟨2 * i.1 + 1, by omega⟩) / Real.log (s ⟨2 * i.1 + 2, by omega⟩)
  have hS_nn : 0 ≤ S_sum := sum_nonneg fun i _ ↦ div_nonneg
    (log_pos_of_million_le (param_ge_million hq hs hsq ⟨2 * i.1 + 1, by omega⟩)).le
    (log_pos_of_million_le (param_ge_million hq hs hsq ⟨2 * i.1 + 2, by omega⟩)).le
  have hlog_ratio_pos : 0 < Real.log (N : ℝ) / Real.log (s ⟨0, by omega⟩) := by
    have h1 := log_pos_of_million_le (param_ge_million hq hs hsq ⟨0, by omega⟩)
    have h2 : Real.log (s ⟨0, by omega⟩) < Real.log (N : ℝ) :=
      Real.log_lt_log (by linarith [param_ge_million hq hs hsq ⟨0, by omega⟩]) hN
    exact div_pos (h1.trans h2) h1
  have hn_large : (10 * s ⟨q - 1, by omega⟩ + 20 : ℝ) < (n : ℝ) := by linarith
  let emb : Fin n ↪o Fin N := C.orderEmbOfFin rfl
  let a : Fin n → ℝ := fun i ↦ ((emb i).1 : ℝ)
  have ha_strict : StrictMono a := fun i j hij ↦
    Nat.cast_lt.mpr (Fin.lt_def.mp (emb.strictMono hij))
  let b : ℕ → ℝ := fun i ↦
    if h : i < n / 2 then a ⟨n - 1 - i, by omega⟩ - a ⟨i, by omega⟩ else 0
  have hb_ge_one : ∀ i < n / 2, (1 : ℝ) ≤ b i := by
    intro i hi
    simp only [b, hi, ↓reduceDIte, a]
    have hlt : (emb ⟨i, by omega⟩).1 < (emb ⟨n - 1 - i, by omega⟩).1 :=
      emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hnat : (emb ⟨i, by omega⟩).1 + 1 ≤ (emb ⟨n - 1 - i, by omega⟩).1 := hlt
    have hcast : ((emb ⟨i, by omega⟩).1 : ℝ) + 1 ≤ ((emb ⟨n - 1 - i, by omega⟩).1 : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hb_anti : ∀ i j, i < j → j < n / 2 → b j < b i := by
    intro i j hij hj
    simp only [b, hij.trans hj, hj, ↓reduceDIte]
    have h1 : a ⟨i, by omega⟩ < a ⟨j, by omega⟩ := ha_strict (Fin.mk_lt_mk.mpr hij)
    have h2 : a ⟨n - 1 - j, by omega⟩ < a ⟨n - 1 - i, by omega⟩ :=
      ha_strict (Fin.mk_lt_mk.mpr (by omega))
    linarith
  have hn_ge2 : 2 ≤ n := by
    have : (2 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this.le
  have hb_lt_N : b 0 < (N : ℝ) := by
    simp only [b, show 0 < n / 2 by omega, ↓reduceDIte, a]
    have htop : ((emb ⟨n - 1 - 0, by omega⟩).1 : ℝ) < (N : ℝ) := by
      exact_mod_cast (emb ⟨n - 1 - 0, by omega⟩).2
    have hbot : (0 : ℝ) ≤ ((emb ⟨0, by omega⟩).1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hhalf_ge : (n : ℝ) / 2 - 1 < (n / 2 : ℕ) := by
    have hdiv : n ≤ 2 * (n / 2) + 1 := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  have hbound : 5 * (Real.log (N : ℝ) / Real.log (s ⟨0, by omega⟩)) + 5 * S_sum < (n / 2 : ℕ) := by
    linarith
  obtain ⟨k, hk0, hcond0, hstep, hkp⟩ :=
    exists_clique_seq hq hs hsq hN hb_ge_one hb_anti hb_lt_N hbound p le_rfl
  have hk_mono : ∀ i j : Fin (p + 1), i < j → k i + 2 ≤ k j := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hij' : i < j := hij
    have hrec : ∀ d : ℕ, (hd : i + d + 1 < p + 1) →
        k ⟨i, hi⟩ + 2 ≤ k ⟨i + d + 1, hd⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        exact (hstep i (by omega)).1
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := (hstep (i + d + 1) (by omega)).1
        have heq : (⟨i + d + 1 + 1, hd⟩ : Fin (p + 1)) = ⟨i + (d + 1) + 1, hd⟩ := by
          ext; dsimp; omega
        rw [heq] at h2
        omega
    have hres := hrec (j - i - 1) (by omega)
    have hjeq : (⟨i + (j - i - 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨j, hj⟩ := by
      ext; dsimp; omega
    rwa [hjeq] at hres
  have hkp_lt : k ⟨p, by omega⟩ < n / 2 := by
    have : (k ⟨p, by omega⟩ : ℝ) < (n / 2 : ℕ) := hkp.trans_lt hbound
    exact_mod_cast this
  have hk_lt : ∀ j : Fin (p + 1), k j < n / 2 := by
    intro j
    by_cases hjp : j.1 < p
    · have := hk_mono j ⟨p, by omega⟩ (Fin.mk_lt_mk.mpr hjp)
      omega
    · have hjeq : j = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]; exact hkp_lt
  have hs_pos : ∀ j : Fin q, 0 < s j := fun j ↦ by linarith [param_ge_million hq hs hsq j]
  have hb_k_pos : ∀ j : Fin (p + 1), 0 < b (k j) := fun j ↦
    lt_of_lt_of_le zero_lt_one (hb_ge_one (k j) (hk_lt j))
  have htele := clique_telescope (by omega : 2 * p + 1 ≤ q) hs_pos hb_k_pos hcond0
    (fun j hj ↦ (hstep j hj).2) p le_rfl
  let leftIdx : Fin (2 * p + 2) → ℕ := fun i ↦
    if i.1 % 2 = 0 then k ⟨i.1 / 2, by omega⟩ - 1 else k ⟨i.1 / 2, by omega⟩
  have hleft_strict : StrictMono leftIdx := by
    intro i j hij
    have hle : i.1 / 2 ≤ j.1 / 2 := Nat.div_le_div_right hij.le
    by_cases hdiv : i.1 / 2 = j.1 / 2
    · have hi0 : i.1 % 2 = 0 := by omega
      have hj1 : j.1 % 2 ≠ 0 := by omega
      simp only [leftIdx, hi0, ↓reduceIte, hj1]
      have hkpos : 1 ≤ k ⟨i.1 / 2, by omega⟩ := by
        by_cases h0 : i.1 / 2 = 0
        · have heq : (⟨i.1 / 2, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext h0
          rw [heq]; exact hk0
        · have := hk_mono ⟨0, by omega⟩ ⟨i.1 / 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          omega
      have heq : (⟨i.1 / 2, by omega⟩ : Fin (p + 1)) = ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
      rw [heq] at hkpos ⊢
      omega
    · have hlt : (⟨i.1 / 2, by omega⟩ : Fin (p + 1)) < ⟨j.1 / 2, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hgap := hk_mono _ _ hlt
      simp only [leftIdx]
      split_ifs <;> omega
  have hleft_le_kp : ∀ i : Fin (2 * p + 2), leftIdx i ≤ k ⟨p, by omega⟩ := by
    intro i
    by_cases hlt : i.1 / 2 < p
    · have hgap := hk_mono ⟨i.1 / 2, by omega⟩ ⟨p, by omega⟩ (Fin.mk_lt_mk.mpr hlt)
      simp only [leftIdx]; split_ifs <;> omega
    · have heq : (⟨i.1 / 2, by omega⟩ : Fin (p + 1)) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [leftIdx, heq]; split_ifs <;> omega
  have hsum_left_part :
      ∑ i : Fin (2 * p + 2),
        (-1 : ℝ) ^ i.1 * altWeights s ⟨i.1, by omega⟩ * b (leftIdx i) =
      ∑ j : Fin (p + 1),
        (altWeights s ⟨2 * j.1, by omega⟩ * b (k ⟨j.1, by omega⟩ - 1) -
         altWeights s ⟨2 * j.1 + 1, by omega⟩ * b (k ⟨j.1, by omega⟩)) := by
    let g : ℕ → ℝ := fun i ↦
      if hi : i < 2 * p + 2 then
        (-1 : ℝ) ^ i * altWeights s ⟨i, by omega⟩ * b (leftIdx ⟨i, hi⟩)
      else 0
    have hlhs : ∑ i : Fin (2 * p + 2),
        (-1 : ℝ) ^ i.1 * altWeights s ⟨i.1, by omega⟩ * b (leftIdx i) =
        ∑ i : Fin (2 * (p + 1)), g i.1 := by
      refine sum_nbij' (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ Fin.ext rfl) fun i _ ↦ ?_
      simp only [g, i.2, ↓reduceDIte]
    rw [hlhs, sum_fin_two_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [g, show 2 * j.1 < 2 * p + 2 by omega, show 2 * j.1 + 1 < 2 * p + 2 by omega,
      ↓reduceDIte]
    have hpow0 : (-1 : ℝ) ^ (2 * j.1) = 1 := by simp [pow_mul]
    have hpow1 : (-1 : ℝ) ^ (2 * j.1 + 1) = -1 := by simp [pow_succ, pow_mul]
    have hl0 : leftIdx ⟨2 * j.1, by omega⟩ = k ⟨j.1, by omega⟩ - 1 := by
      simp only [leftIdx, Nat.mul_mod_right, ↓reduceIte]
      have hdiv : (⟨2 * j.1 / 2, by omega⟩ : Fin (p + 1)) = ⟨j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hdiv]
    have hl1 : leftIdx ⟨2 * j.1 + 1, by omega⟩ = k ⟨j.1, by omega⟩ := by
      simp only [leftIdx, show (2 * j.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      have hdiv : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hdiv]
    rw [hpow0, hpow1, hl0, hl1]
    ring
  by_cases hqodd : q % 2 = 1
  · have hqeq : q = 2 * p + 1 := by omega
    let v : Fin (2 * q + 2) → Fin N := fun idx ↦
      if h : idx.1 < q + 1 then
        emb ⟨leftIdx ⟨idx.1, by omega⟩, by have := hleft_le_kp ⟨idx.1, by omega⟩; omega⟩
      else
        emb ⟨n - 1 - leftIdx ⟨2 * q + 1 - idx.1, by omega⟩,
          by have := hleft_le_kp ⟨2 * q + 1 - idx.1, by omega⟩; omega⟩
    have hv_strict : StrictMono v := by
      intro x y hxy
      simp only [v]
      split_ifs with hx hy hy
      · exact emb.strictMono (Fin.mk_lt_mk.mpr (hleft_strict (Fin.mk_lt_mk.mpr hxy)))
      · have h1 := hleft_le_kp ⟨x.1, by omega⟩
        have h2 := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · omega
      · have hlt : leftIdx ⟨2 * q + 1 - y.1, by omega⟩ < leftIdx ⟨2 * q + 1 - x.1, by omega⟩ :=
          hleft_strict (Fin.mk_lt_mk.mpr (by omega))
        have h1 := hleft_le_kp ⟨2 * q + 1 - x.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hv_sub : univ.image v ⊆ C := by
      intro w hw
      rcases mem_image.mp hw with ⟨idx, _, rfl⟩
      simp only [v]
      split_ifs <;> exact orderEmbOfFin_mem C rfl _
    have hedge : univ.image v ∈ (altSemiLinearHypergraph q N (altWeights s)).edges :=
      isClique_iff.mp hC.isClique
        (by rw [card_image_of_injective univ hv_strict.injective, card_fin]) hv_sub
    rw [image_mem_altSemiLinearHypergraph_edges_of_strictMono hv_strict] at hedge
    have hval : altLinForm (altWeights s) (fun idx ↦ ((v idx).1 : ℝ)) =
        ∑ i : Fin (p + 1),
          (altWeights s ⟨2 * i.1, by omega⟩ * b (k ⟨i.1, by omega⟩ - 1) -
           altWeights s ⟨2 * i.1 + 1, by omega⟩ * b (k ⟨i.1, by omega⟩)) := by
      rw [← hsum_left_part, altLinForm_apply]
      refine sum_nbij' (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ Fin.ext rfl) fun i _ ↦ ?_
      have hli : leftIdx ⟨i.1, by omega⟩ < n / 2 :=
        lt_of_le_of_lt (hleft_le_kp ⟨i.1, by omega⟩) hkp_lt
      simp only [v, show ¬2 * q + 1 - i.1 < q + 1 by omega, i.2, b, hli, ↓reduceDIte, a]
      have hsub : 2 * q + 1 - (2 * q + 1 - i.1) = i.1 := by omega
      have hfin : (⟨2 * q + 1 - (2 * q + 1 - i.1), by omega⟩ : Fin (2 * p + 2)) =
          ⟨i.1, by omega⟩ := Fin.ext hsub
      simp only [hfin]
    have hneg : -(altWeights s ⟨2 * p + 1, by omega⟩ / 2) * b (k ⟨p, by omega⟩) < 0 := by
      have ht := altWeights_pos hs_pos ⟨2 * p + 1, by omega⟩
      have hb := hb_k_pos ⟨p, by omega⟩
      nlinarith
    linarith
  · have hqeq : q = 2 * p + 2 := by omega
    have hgap_cond : (2 * k ⟨p, by omega⟩ : ℝ) + 2 * s ⟨q - 1, by omega⟩ + 3 ≤ (n : ℝ) := by
      linarith
    have hkn : 2 * k ⟨p, by omega⟩ + 3 ≤ n := by
      have : (2 * k ⟨p, by omega⟩ + 3 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨idx, hidx_lo, hidx_hi, hidx_gap⟩ :=
      exists_small_gap ha_strict (by linarith) hkn hgap_cond
    let v : Fin (2 * q + 2) → Fin N := fun j ↦
      if h1 : j.1 < q then
        emb ⟨leftIdx ⟨j.1, by omega⟩, by have := hleft_le_kp ⟨j.1, by omega⟩; omega⟩
      else if h2 : j.1 = q then
        emb ⟨idx, by omega⟩
      else if h3 : j.1 = q + 1 then
        emb ⟨idx + 1, by omega⟩
      else
        emb ⟨n - 1 - leftIdx ⟨2 * q + 1 - j.1, by omega⟩,
          by have := hleft_le_kp ⟨2 * q + 1 - j.1, by omega⟩; omega⟩
    have hv_strict : StrictMono v := by
      intro x y hxy
      simp only [v]
      split_ifs with hx1 hy1 hy2 hy3 hy1 hy2 hy3 hy1 hy2 hy3 hy1 hy2 hy3
      all_goals try omega
      · exact emb.strictMono (Fin.mk_lt_mk.mpr (hleft_strict (Fin.mk_lt_mk.mpr hxy)))
      · have := hleft_le_kp ⟨x.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · have := hleft_le_kp ⟨x.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · have h1 := hleft_le_kp ⟨x.1, by omega⟩
        have h2 := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · have := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · have := hleft_le_kp ⟨2 * q + 1 - y.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · have hlt := hleft_strict (show (⟨2 * q + 1 - y.1, by omega⟩ : Fin (2 * p + 2)) <
          ⟨2 * q + 1 - x.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have h1 := hleft_le_kp ⟨2 * q + 1 - x.1, by omega⟩
        exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hv_sub : univ.image v ⊆ C := by
      intro w hw
      rcases mem_image.mp hw with ⟨j, _, rfl⟩
      simp only [v]
      split_ifs <;> exact orderEmbOfFin_mem C rfl _
    have hedge : univ.image v ∈ (altSemiLinearHypergraph q N (altWeights s)).edges :=
      isClique_iff.mp hC.isClique
        (by rw [card_image_of_injective univ hv_strict.injective, card_fin]) hv_sub
    rw [image_mem_altSemiLinearHypergraph_edges_of_strictMono hv_strict] at hedge
    have hval : altLinForm (altWeights s) (fun j ↦ ((v j).1 : ℝ)) =
        (∑ i : Fin (p + 1),
          (altWeights s ⟨2 * i.1, by omega⟩ * b (k ⟨i.1, by omega⟩ - 1) -
           altWeights s ⟨2 * i.1 + 1, by omega⟩ * b (k ⟨i.1, by omega⟩))) +
        altWeights s ⟨q, by omega⟩ * (a ⟨idx + 1, by omega⟩ - a ⟨idx, by omega⟩) := by
      rw [altLinForm_apply, Fin.sum_univ_castSucc]
      have hlast : (-1 : ℝ) ^ (Fin.last q).1 * altWeights s (Fin.last q) *
          (((v ⟨2 * q + 1 - (Fin.last q).1, by omega⟩).1 : ℝ) -
            ((v ⟨(Fin.last q).1, by omega⟩).1 : ℝ)) =
          altWeights s ⟨q, by omega⟩ * (a ⟨idx + 1, by omega⟩ - a ⟨idx, by omega⟩) := by
        have hqeven : (-1 : ℝ) ^ q = 1 := by
          rw [hqeq, show 2 * p + 2 = 2 * (p + 1) by omega]; simp [pow_mul]
        have hv1 : v ⟨2 * q + 1 - q, by omega⟩ = emb ⟨idx + 1, by omega⟩ := by
          have hidx : (⟨2 * q + 1 - q, by omega⟩ : Fin (2 * q + 2)) = ⟨q + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          simp only [v, show ¬q + 1 < q by omega, show q + 1 ≠ q by omega, ↓reduceDIte]
        have hv0 : v ⟨q, by omega⟩ = emb ⟨idx, by omega⟩ := by
          simp only [v, show ¬q < q by omega, ↓reduceDIte]
        change (-1 : ℝ) ^ q * altWeights s ⟨q, by omega⟩ *
          (((v ⟨2 * q + 1 - q, by omega⟩).1 : ℝ) - ((v ⟨q, by omega⟩).1 : ℝ)) = _
        rw [hqeven, hv1, hv0]
        simp only [a, one_mul]
      rw [hlast]
      congr 1
      rw [← hsum_left_part]
      refine sum_nbij' (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1, by omega⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ Fin.ext rfl) fun i _ ↦ ?_
      have hli : leftIdx ⟨i.1, by omega⟩ < n / 2 :=
        lt_of_le_of_lt (hleft_le_kp ⟨i.1, by omega⟩) hkp_lt
      simp only [Fin.val_castSucc, v, i.2,
        show ¬2 * q + 1 - i.1 < q by omega, show 2 * q + 1 - i.1 ≠ q by omega,
        show 2 * q + 1 - i.1 ≠ q + 1 by omega, b, hli, ↓reduceDIte, a]
      have hsub : 2 * q + 1 - (2 * q + 1 - i.1) = i.1 := by omega
      have hfin : (⟨2 * q + 1 - (2 * q + 1 - i.1), by omega⟩ : Fin (2 * p + 2)) =
          ⟨i.1, by omega⟩ := Fin.ext hsub
      have hcast : i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
      simp only [hfin, hcast]
    have htq : altWeights s ⟨q, by omega⟩ =
        s ⟨q - 1, by omega⟩ * altWeights s ⟨2 * p + 1, by omega⟩ := by
      have h1 : (⟨q, by omega⟩ : Fin (q + 1)) = ⟨(q - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * p + 1, by omega⟩ : Fin (q + 1)) = ⟨q - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]
      exact altWeights_succ s (q - 1) (by omega)
    have hgap_t : altWeights s ⟨q, by omega⟩ * (a ⟨idx + 1, by omega⟩ - a ⟨idx, by omega⟩) <
        altWeights s ⟨2 * p + 1, by omega⟩ / 2 * b (k ⟨p, by omega⟩) := by
      have ht_pos : 0 < altWeights s ⟨2 * p + 1, by omega⟩ :=
        altWeights_pos hs_pos ⟨2 * p + 1, by omega⟩
      have hb_eq : b (k ⟨p, by omega⟩) =
          a ⟨n - 1 - k ⟨p, by omega⟩, by omega⟩ - a ⟨k ⟨p, by omega⟩, by omega⟩ := by
        simp only [b, hkp_lt, ↓reduceDIte]
      rw [htq, hb_eq]
      have hmul := mul_lt_mul_of_pos_left hidx_gap ht_pos
      linarith
    linarith

end Lemma17

end Papers.arxiv_2208_01010
